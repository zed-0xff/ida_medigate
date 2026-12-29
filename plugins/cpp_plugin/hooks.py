import ast
import logging
import re
import operator
import pathlib
import ida_dirtree
import ida_frame
import ida_funcs
import ida_hexrays
import ida_idp
import ida_kernwin
import ida_nalt
import ida_name
import ida_pro
import ida_typeinf
import ida_xref
import idautils
import idc
from idc import BADADDR
from ida_medigate import cpp_utils, utils

# because we can't override dblclick event default action :(
from PySide6 import QtCore, QtWidgets
def is_alt_down():
    modifiers = QtWidgets.QApplication.keyboardModifiers()
    return bool(modifiers & QtCore.Qt.AltModifier)
# end

# LOG_PATH = pathlib.Path("/tmp/cpp_plugin.log")

# if not LOG_PATH.exists():
#     if not LOG_PATH.parent.exists():
#         LOG_PATH.parent.mkdir()
#     LOG_PATH.touch()

# logging.basicConfig(
#     filename=LOG_PATH.absolute(),
#     filemode="a",
#     level=logging.DEBUG,
#     format="%(asctime)s - %(levelname)s - %(filename)s:%(funcName)s:%(lineno)d - %(message)s",
# )

class CPPHooks(ida_idp.IDB_Hooks):
    def __init__(self, is_decompiler_on):
        super(CPPHooks, self).__init__()
        self.is_decompiler_on = is_decompiler_on

    def renamed(self, ea, new_name, is_local_name, old_name):
        logging.info(f"in renamed({ea}, {new_name}, {is_local_name}, {old_name})")
        if utils.is_func(ea):
            func, args_list = cpp_utils.post_func_name_change(new_name, ea)
            self.unhook()
            try:
                # Execute all operations (might be wrapper function or batch operations)
                for args in args_list:
                    func(*args)
            finally:
                self.hook()
        return 0

    def func_updated(self, pfn):
        # IDB_Hooks.func_updated receives a func_t*, not an address
        ea = pfn.start_ea if hasattr(pfn, "start_ea") else pfn
        logging.info(f"in func_updated({ea=})")
        func, args_list = cpp_utils.post_func_type_change(ea)
        self.unhook()
        for args in args_list:
            func(*args)
        self.hook()
        return 0

    def struc_member_changed(self, sptr, mptr):
        logging.info(f"in struc_member_changed({sptr=}, {mptr=})")
        cpp_utils.post_struct_member_type_change(mptr)
        return 0

    def lt_udm_renamed(self, udt_name, udm, oldname):
        logging.info(f"in lt_udm_renamed(udt_name={udt_name}, udm={udm}, oldname={oldname})")
        # Get the new member name from udm
        new_name = udm.name
        if not new_name:
            return 0
        
        func, args_list = cpp_utils.post_struct_member_name_change(udt_name, udm, new_name, oldname)
        if func is not None:
            self.unhook()
            try:
                # Execute all operations
                for args in args_list:
                    func(*args)
            finally:
                self.hook()
        return 0

    def ti_changed(self, ea, typeinf, fnames):
        logging.info(f"in ti_change({ea=}, {typeinf=}, {fnames=})")
        if self.is_decompiler_on:
            type_info = ida_typeinf.tinfo_t()
            udm = ida_typeinf.udm_t()
            res = type_info.get_udm_by_tid(udm, ea)
            if res != -1:
                m, name, sptr = res
                if sptr.is_frame():
                    func_ea = ida_funcs.get_func_start(ida_frame.get_func_by_frame(sptr.id))
                    if func_ea != BADADDR:
                        return self.func_updated(func_ea)
            elif utils.is_func(ea):
                return self.func_updated(ida_funcs.get_func_start(ea))
        return 0


SET_SIZE_ACTION = "medigate:set_struct_size"
EDIT_CMT_ACTION = "medigate:edit_type_comment"
SET_SIZE_ACTION_ALT = "medigate:set_struct_size_alt"  # "ß" == Option+S on a Mac keyboard
EDIT_CMT_ACTION_ALT = "medigate:edit_type_comment_alt"  # "÷" == Option+/ on a Mac keyboard
TYPE_WIDGETS = (
    ida_kernwin.BWN_TILIST,
    ida_kernwin.BWN_TITREE,
    ida_kernwin.BWN_TIL_VIEW,
)


def _pseudocode_tinfo(ctx):
    """tinfo_t (struct/union, pointers and arrays stripped) of the type under the cursor in pseudocode."""
    vu = ida_hexrays.get_widget_vdui(ctx.widget)
    if vu is None or not vu.get_current_item(ida_hexrays.USE_KEYBOARD):
        return None
    item = vu.item
    tif = None
    if item.citype == ida_hexrays.VDI_LVAR:
        lvar = item.get_lvar()
        tif = lvar.tif if lvar is not None else None
    elif item.is_citem() and item.e is not None:
        tif = item.e.type
    if tif is None:
        return None
    tif = ida_typeinf.tinfo_t(tif)  # copy
    while tif.is_ptr() or tif.is_array():
        tif = tif.get_pointed_object() if tif.is_ptr() else tif.get_array_element()
    if not tif.get_type_name():
        return None
    # resolve typedefs/forward decls to the named type stored in the til
    named = ida_typeinf.tinfo_t()
    til = ida_typeinf.get_idati()
    if not named.get_named_type(til, tif.get_type_name()):
        return tif
    for _ in range(8):  # follow typedef chains down to the struct
        nxt_name = named.get_next_type_name() if named.is_typedef() else None
        nxt = ida_typeinf.tinfo_t()
        if not nxt_name or not nxt.get_named_type(til, nxt_name):
            break
        named = nxt
    return named


def _selected_tinfo(ctx):
    """tinfo_t of the type selected in a type window, or None.

    Tries ctx.type_ref first, then the Local Types dirtree selection (the
    tree/list views don't fill type_ref)."""
    if ctx.widget_type == ida_kernwin.BWN_PSEUDOCODE:
        return _pseudocode_tinfo(ctx)
    ref = getattr(ctx, "type_ref", None)
    if ref is not None and ref.tif is not None:
        return ref.tif
    sel = getattr(ctx, "dirtree_selection", None)
    if sel is None or len(sel) == 0:
        return None
    dt = ida_dirtree.get_std_dirtree(ida_dirtree.DIRTREE_LOCAL_TYPES)
    de = dt.resolve_cursor(sel[0])
    if not de.valid() or de.isdir:
        return None
    til = ida_typeinf.get_idati()
    name = ida_typeinf.get_numbered_type_name(til, de.idx)
    if not name:
        return None
    tif = ida_typeinf.tinfo_t()
    if not tif.get_named_type(til, name):
        return None
    return tif


def _struct_ref(ctx):
    """Return the tinfo_t of the struct under the cursor (also body-less/forward-declared ones), or None."""
    tif = _selected_tinfo(ctx)
    if tif is not None and (tif.is_struct() or tif.is_udt() or tif.is_forward_decl()):
        return tif
    # pseudocode: types reached by name (templates etc.) may not report as struct; accept any named non-enum type
    if tif is not None and ctx.widget_type == ida_kernwin.BWN_PSEUDOCODE and tif.get_type_name() and not tif.is_enum():
        return tif
    return None


class _TypeActionHandler(ida_kernwin.action_handler_t):
    def update(self, ctx):
        # the shortcut is global, so enable only in Local Types / pseudocode
        if ctx.widget_type not in TYPE_WIDGETS + (ida_kernwin.BWN_PSEUDOCODE,) and "Local Types" not in (ctx.widget_title or ""):
            return ida_kernwin.AST_DISABLE_FOR_WIDGET
        if _struct_ref(ctx) is not None:
            return ida_kernwin.AST_ENABLE_FOR_WIDGET
        return ida_kernwin.AST_DISABLE_FOR_WIDGET


def _strip_cmt_prefix(text):
    """IDA adds the "// " itself when it shows a type comment; never store it."""
    return "\n".join(re.sub(r"^\s*//\s?", "", line) for line in text.split("\n"))


class EditPrefixCommentHandler(_TypeActionHandler):
    def activate(self, ctx):
        tif = _struct_ref(ctx)
        if tif is None:
            return 0
        name = tif.get_type_name()
        cur = tif.get_type_cmt() or ""
        # one-line input: real newlines are shown/typed as a literal "\n"
        new = ida_kernwin.ask_str(cur.replace("\n", "\\n"), ida_kernwin.HIST_CMT, f'"prefix" comment:')
        if new is None:
            return 0
        new = new.replace("\\n", "\n")
        if new == cur:
            return 0
        rc = tif.set_type_cmt(new)
        if rc != ida_typeinf.TERR_OK:
            print(f"[!] {name}: set_type_cmt failed: {ida_typeinf.tinfo_errstr(rc)}")
            return 0
        return 1


def _selected_struct_tifs(ctx):
    """All struct tinfo_t's selected in a type window (several in the Local Types tree), else the single one."""
    sel = getattr(ctx, "dirtree_selection", None)
    out = []
    if sel is not None and len(sel) > 0:
        dt = ida_dirtree.get_std_dirtree(ida_dirtree.DIRTREE_LOCAL_TYPES)
        til = ida_typeinf.get_idati()
        for i in range(len(sel)):
            de = dt.resolve_cursor(sel[i])
            if not de.valid() or de.isdir:
                continue
            name = ida_typeinf.get_numbered_type_name(til, de.idx)
            tif = ida_typeinf.tinfo_t()
            if name and tif.get_named_type(til, name) and (tif.is_struct() or tif.is_forward_decl()):
                out.append(tif)
    if not out:
        tif = _struct_ref(ctx)
        if tif is not None:
            out.append(tif)
    return out


_BIN_OPS = {
    ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv, ast.Div: operator.floordiv, ast.Mod: operator.mod,
    ast.LShift: operator.lshift, ast.RShift: operator.rshift,
    ast.BitOr: operator.or_, ast.BitAnd: operator.and_, ast.BitXor: operator.xor,
    ast.Pow: operator.pow,
}
_UN_OPS = {ast.UAdd: operator.pos, ast.USub: operator.neg, ast.Invert: operator.invert}


def eval_int_expr(text):
    """Evaluate an integer expression like '4*3', '0x10+8', '(1<<8)-4'. Raises ValueError on anything else."""
    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int) and not isinstance(n.value, bool):
            return n.value
        if isinstance(n, ast.BinOp) and type(n.op) in _BIN_OPS:
            return _BIN_OPS[type(n.op)](ev(n.left), ev(n.right))
        if isinstance(n, ast.UnaryOp) and type(n.op) in _UN_OPS:
            return _UN_OPS[type(n.op)](ev(n.operand))
        raise ValueError("unsupported expression")
    try:
        return ev(ast.parse(text.strip(), mode="eval"))
    except (SyntaxError, ZeroDivisionError, OverflowError, TypeError) as e:
        raise ValueError(str(e))


class SetStructSizeHandler(_TypeActionHandler):
    def update(self, ctx):
        # the shortcut is global, so enable only in Local Types / pseudocode
        if ctx.widget_type not in TYPE_WIDGETS + (ida_kernwin.BWN_PSEUDOCODE,) and "Local Types" not in (ctx.widget_title or ""):
            return ida_kernwin.AST_DISABLE_FOR_WIDGET
        res = ida_kernwin.AST_ENABLE_FOR_WIDGET if _selected_struct_tifs(ctx) else ida_kernwin.AST_DISABLE_FOR_WIDGET
        if ctx.widget_type == ida_kernwin.BWN_PSEUDOCODE and res != getattr(self, "_dbg_last", None):  # TEMP DEBUG
            self._dbg_last = res
            t = _pseudocode_tinfo(ctx)
            vu = ida_hexrays.get_widget_vdui(ctx.widget)
            print("[medigate][dbg] set-size update -> %s; tif=%s; citype=%s" % (res, t, vu.item.citype if vu else None))
        return res

    def activate(self, ctx):
        tifs = _selected_struct_tifs(ctx)
        if not tifs:
            return 0

        def cur_size(tif):
            sz = tif.get_size()
            return 0 if sz == BADADDR or tif.is_forward_decl() else sz

        sizes = set(cur_size(t) for t in tifs)
        cur = sizes.pop() if len(sizes) == 1 else None
        what = tifs[0].get_type_name() if len(tifs) == 1 else f"{len(tifs)} types"
        default = f"0x{cur:X}" if cur is not None else ""
        cur_txt = f"0x{cur:X}" if cur is not None else "mixed"
        answer = ida_kernwin.ask_str(default, 0, f"New size (current: {cur_txt})")
        if not answer:
            return 0
        try:
            new_size = eval_int_expr(answer)
        except ValueError:
            print(f"[!] set size: bad number {answer!r}")
            return 0
        if new_size < 0:
            return 0
        for tif in tifs:
            name = tif.get_type_name()
            old = cur_size(tif)
            res = cpp_utils.set_struct_size(name, new_size)
            print(f"[+] {name}: size 0x{old:X} -> 0x{res:X}")
        if ctx.widget_type == ida_kernwin.BWN_PSEUDOCODE:
            vu = ida_hexrays.get_widget_vdui(ctx.widget)
            if vu is not None:
                vu.refresh_view(True)
        return 1


class CPPPopupHooks(ida_kernwin.UI_Hooks):
    """Adds 'Set size...' to the right-click menu of the types windows/lists."""

    def __init__(self):
        super().__init__()
        for name, label, handler, shortcut in (
            (SET_SIZE_ACTION, "Set size...", SetStructSizeHandler(), "Alt+S"),
            (SET_SIZE_ACTION_ALT, "Set size... (Option+S)", SetStructSizeHandler(), "ß"),
            (EDIT_CMT_ACTION, 'Set "prefix" comment...', EditPrefixCommentHandler(), "Alt+/"),
            (EDIT_CMT_ACTION_ALT, 'Set "prefix" comment... (Option+/)', EditPrefixCommentHandler(), "÷"),
        ):
            ida_kernwin.register_action(
                ida_kernwin.action_desc_t(name, label, handler, shortcut)
            )

    def finish_populating_widget_popup(self, widget, popup_handle, ctx=None):
        wt = ida_kernwin.get_widget_type(widget)
        title = ida_kernwin.get_widget_title(widget)
        if wt not in TYPE_WIDGETS and "Local Types" not in (title or ""):
            return  # dirtree fallback below only knows the Local Types tree
        if ctx is None or _struct_ref(ctx) is None:
            return
        ida_kernwin.attach_action_to_popup(widget, popup_handle, SET_SIZE_ACTION, None)
        ida_kernwin.attach_action_to_popup(widget, popup_handle, EDIT_CMT_ACTION, None)


class CPPUIHooks(ida_kernwin.View_Hooks):
    def view_dblclick(self, viewer, point):
        widget_type = ida_kernwin.get_widget_type(viewer)
        if not (widget_type == ida_kernwin.BWN_PSEUDOCODE or widget_type == ida_kernwin.BWN_TILIST):
            return
        # Decompiler or Structures window

        if not is_alt_down():
            return

        vu = ida_hexrays.get_widget_vdui(viewer)
        item = vu.item
        e = item.e
        if not e:
            return

        if e.op == ida_hexrays.cot_call:
            e = e.x

        if e.op != ida_hexrays.cot_memptr:
            print(f"[?] unexpected value of e.op = {e.op}")
            return

        left = e.x      # e.g., pApp->vfptr
        member = e.m    # member offset/index
        struct_t = left.type.get_pointed_object()
        field = struct_t.get_udm_by_offset(member*8)[1]
        if not field:
            print(f"[?] {struct_t.dstr()}: no field @ {member}")
            return

        cmt = field.cmt
        if cmt and cmt != '':
            ea = int(cmt, 16)
            idc.jumpto(ea)


class Polymorphism_fixer_visitor_t(ida_hexrays.ctree_visitor_t):
    def __init__(self, cfunc):
        ida_hexrays.ctree_visitor_t.__init__(self, ida_hexrays.CV_PARENTS)
        self.cfunc = cfunc
        self.counter = 0
        self.selections = []

    def get_vtables_union_name(self, expr) -> str | None:
        logging.info(f"in get_vtables_union_name({expr=})")
        if expr.op != ida_hexrays.cot_memref:
            return None
        typeinf = expr.type
        if typeinf is None:
            return None
        if not typeinf.is_union():
            return None
        union_name: str = typeinf.get_type_name()
        if not cpp_utils.is_vtables_union_name(union_name):
            return None
        return union_name

    def build_classes_chain(self, expr):
        logging.info(f"in build_classes_chain({expr=})")
        chain = []
        n_expr = expr.x
        while n_expr.op == ida_hexrays.cot_memref:
            chain.insert(0, n_expr.type.get_type_name())
            n_expr = n_expr.x
        chain.insert(0, n_expr.type.get_type_name())
        if n_expr.op == ida_hexrays.cot_memptr:
            chain.insert(0, n_expr.x.type.get_pointed_object().get_type_name())
        elif n_expr.op == ida_hexrays.cot_idx:
            logging.debug("encountered idx, skipping")
            return None
        return chain

    def find_best_member(self, chain, union_name: str) -> ida_typeinf.udm_t:
        logging.info(f"in find_best_member({chain=}, {union_name=})")
        for cand in chain:
            result: int = ida_typeinf.get_udm_by_fullname(union_name + "." + cand)
            if result != -1:
                _, m = ida_typeinf.tinfo_t(name=union_name).get_udm(result)
                logging.debug("Found class: %s, offset=%d", cand, m.offset)
                return m
        return None

    def get_vtable_sptr(self, m: ida_typeinf.udm_t):
        logging.info(f"in get_vtable_sptr({m=})")
        vtable_type = utils.get_member_tinfo(m)
        if not (vtable_type and vtable_type.is_ptr()):
            logging.debug("vtable_type isn't ptr %s", vtable_type)
            return None

        vtable_struc_typeinf = vtable_type.get_pointed_object()
        if not (vtable_struc_typeinf and vtable_struc_typeinf.is_struct()):
            logging.debug("vtable isn't struct (%s)", vtable_struc_typeinf.dstr())
            return None

        vtable_struct_name: str = vtable_struc_typeinf.get_type_name()
        try:
            vtable_sptr = utils.get_sptr_by_name(vtable_struct_name)
        except ValueError:
            logging.debug(
                "0x%x: Oh no %s is not a valid struct",
                self.cfunc.entry_ea,
                vtable_struct_name,
            )
            return None

        return vtable_sptr

    def get_ancestors(self):
        logging.info(f"in get_ancestors()")
        vtable_expr = self.parents.back().cexpr
        if vtable_expr.op not in (ida_hexrays.cot_memptr, ida_hexrays.cot_memref):
            return None

        if self.parents.size() < 2:
            logging.debug("parents size less than 2 (%d)", self.parents.size())
            return None

        idx_cexpr = None
        funcptr_parent = None
        funcptr_item = self.parents.at(self.parents.size() - 2)
        if not funcptr_item.is_expr():
            logging.debug(
                "funcptr_item is not expr!: %s %s %d",
                type(funcptr_item),
                funcptr_item.is_expr(),
                funcptr_item.op,
            )
            return None
        funcptr_expr = funcptr_item.cexpr
        if funcptr_expr.op == ida_hexrays.cot_idx:
            idx_cexpr = funcptr_expr
            if self.parents.size() < 4:
                logging.debug(
                    "there is idx but parents size less than 3 (%d)",
                    self.parents.size(),
                )
                return None

            funcptr_expr = self.parents.at(self.parents.size() - 3)
            if not funcptr_expr.is_expr():
                logging.debug("funcptr isn't expr")
                return None
            funcptr_expr = funcptr_expr.cexpr
            funcptr_parent = self.parents.at(self.parents.size() - 4)
            if not funcptr_parent.is_expr():
                logging.debug("funcptr_parent isn't expr")
                return None
            funcptr_parent = funcptr_parent.cexpr
        if funcptr_expr.op not in (ida_hexrays.cot_memptr, ida_hexrays.cot_memref):

            logging.debug("funcptr_expr isn't -> (%s)", funcptr_expr.opname)
            return None

        return funcptr_parent, funcptr_expr, idx_cexpr, vtable_expr

    def fix_member_idx(self, idx_cexpr):
        logging.info(f"in fix_member_idx({idx_cexpr=})")
        num = 0
        if idx_cexpr:
            # wrong vtable*, so it might be too short struct, like:
            #   .vtable.PdmAcqServiceIf[1].___cxa_pure_virtual_2
            if idx_cexpr.y.op != ida_hexrays.cot_num:
                logging.debug(
                    "0x%x: idx doesn't contains a num but %s",
                    self.cfunc.entry_ea,
                    idx_cexpr.y.opname,
                )
                return -1
            num = idx_cexpr.y.get_const_value()
            if not (idx_cexpr.type and idx_cexpr.type.is_struct()):
                logging.debug(
                    "0x%x idx type isn't struct %s", self.cfunc.entry_ea, idx_cexpr.type
                )
                return -1
            idx_struct: ida_typeinf.tinfo_t = idx_cexpr.type
            if idx_struct is None:
                logging.debug(
                    "0x%x idx type isn't pointing to struct %s",
                    self.cfunc.entry_ea,
                    idx_cexpr.type,
                )
                return -1
            struct_size = idx_struct.get_size()
            num *= struct_size
        return num

    def get_vtable_member_type(self, vtable_sptr: ida_typeinf.tinfo_t, offset: int):
        logging.info(f"in get_vtable_member_type({vtable_sptr=}, {offset=})")
        vtable_struct_name: str = vtable_sptr.get_type_name()
        try:
            funcptr_idx, funcptr_member = vtable_sptr.get_udm_by_offset(offset)
        except TypeError as e:
            logging.exception("0x%x: bad offset: 0x%x", self.cfunc.entry_ea, offset)
            return None

        if funcptr_member is None:
            logging.debug(
                "0x%x:  %s.%d is not a valid struct member",
                self.cfunc.entry_ea,
                vtable_struct_name,
                offset,
            )
            return None

        funcptr_member_type = utils.get_member_tinfo(funcptr_member)
        if not funcptr_member_type.is_funcptr():
            logging.debug(
                "0x%x: member type (%s) isn't funcptr!",
                self.cfunc.entry_ea,
                funcptr_member_type.dstr(),
            )
            return None

        return funcptr_member_type

    def find_funcptr(self, m: ida_typeinf.udm_t) -> ida_typeinf.tinfo_t | None:
        logging.info(f"in find_funcptr({m=})")
        ancestors = self.get_ancestors()
        if ancestors is None:
            return None
        funcptr_parent, funcptr_expr, idx_cexpr, vtable_expr = ancestors

        vtable_sptr = self.get_vtable_sptr(m)
        if vtable_sptr is None:
            return None
        offset = self.fix_member_idx(idx_cexpr)
        if offset == -1:
            return None
        funcptr_member_type = self.get_vtable_member_type(
            vtable_sptr,
            funcptr_expr.m + offset
        )
        return funcptr_member_type

    def dump_expr(self, e):
        logging.debug("dump: %s", e.opname)
        while e.op in [
            ida_hexrays.cot_memref,
            ida_hexrays.cot_memptr,
            ida_hexrays.cot_cast,
            ida_hexrays.cot_call,
        ]:
            if e.op in [ida_hexrays.cot_memref, ida_hexrays.cot_memptr]:
                logging.debug("(%s, %d, %s", e.opname, e.m, e.type.dstr())
            else:
                logging.debug("(%s, %s", e.opname, e.type.dstr())
            e = e.x

    def find_ea(self):
        logging.info(f"in find_ea()")
        i = self.parents.size() - 1
        parent = self.parents.at(i)
        ea = BADADDR
        while i >= 0 and (parent.is_expr() or parent.op == ida_hexrays.cit_expr):
            if parent.cexpr.ea != BADADDR:
                ea = parent.cexpr.ea
                break
            i -= 1
            parent = self.parents.at(i)
        return ea

    def visit_expr(self, expr):
        logging.info(f"in visit_expr({expr=})")
        union_name = self.get_vtables_union_name(expr)
        if union_name is None:
            return 0
        logging.debug("Found union -%s", union_name)

        chain = self.build_classes_chain(expr)
        if chain is None:
            return 0

        m = self.find_best_member(chain, union_name)
        if m is None:
            return 0

        ea = self.find_ea()

        funcptr_member_type = self.find_funcptr(m)

        if ea == BADADDR:
            logging.debug("BADADDR")
            return 0
        logging.debug("Found VTABLES, ea: 0x%x", ea)
        self.selections.append((ea, m.soff, funcptr_member_type))
        return 0




class HexRaysHooks(ida_hexrays.Hexrays_Hooks):
    def __init__(self, *args):
        ida_hexrays.Hexrays_Hooks.__init__(self, *args)
        self.another_decompile_ea = False

    def maturity(self, cfunc, maturity):
        logging.info(f"in maturity({cfunc=}, {maturity=})")

        if maturity in [ida_hexrays.CMAT_FINAL]:
            if self.another_decompile_ea:
                self.another_decompile_ea = None
                return 0
            # if maturity in [ida_hexrays.CMAT_CPA]:
            # if maturity in [ida_hexrays.CPA]:
            pfv = Polymorphism_fixer_visitor_t(cfunc)
            pfv.apply_to_exprs(cfunc.body, None)
            logging.debug("results: %s", pfv.selections)
            if pfv.selections != []:
                for ea, offset, funcptr_member_type in pfv.selections:
                    intvec = ida_pro.intvec_t()
                    # TODO: Think if needed to distinguished between user
                    #   union members chooses and plugin chooses
                    if not cfunc.get_user_union_selection(ea, intvec):
                        intvec.push_back(offset)
                        cfunc.set_user_union_selection(ea, intvec)
                        if funcptr_member_type is not None:
                            ida_nalt.set_op_tinfo(ea, 0, funcptr_member_type)
                cfunc.save_user_unions()
                self.another_decompile_ea = cfunc.entry_ea
            
            # Note: Virtual function call xrefs are now handled by the referee plugin
            # which propagates xrefs from vtable members to actual functions automatically

        return 0

    def refresh_pseudocode(self, vu):
        logging.info(f"in refresh_pseudocode({vu=})")
        if self.another_decompile_ea:
            logging.debug("decompile again")
            ea = self.another_decompile_ea
            ida_hexrays.mark_cfunc_dirty(ea, False)
            cfunc = ida_hexrays.decompile(ea)
            self.another_decompile_ea = None
            vu.switch_to(cfunc, True)
        return 0
