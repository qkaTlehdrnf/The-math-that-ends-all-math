"""Riemannian geometry as vector addition.

A quantity such as D(x, D(y, z)) - D(br(x, y), z) is a list of numbers, one
per "atom" (a product-free expression): {D(x,D(y,z)): 1, D(br(x,y),z): -1}.
Every rule of geometry used here has the form "this sum is zero", so each
instance of a rule is a vector, and proving a theorem means writing the
goal as a sum of such vectors.

D(x,y)   derivative of the field y in direction x (the connection, nabla)
br(x,y)  Lie bracket          g(x,y)  inner product (the metric)
act(x,f) derivative of the function f in direction x
R(x,y,z) curvature            sm(f,x) the field x multiplied by f
inc, Db, Rb, ii, n: a surface inside a space (see SURFACE)
"""
# argument types and result type; every operation is additive in each place
SIG = {
    "D": ("VV", "V"), "br": ("VV", "V"), "g": ("VV", "F"), "act": ("VF", "F"), "R": ("VVV", "V"), "sm": ("FV", "V"),
    "D2": ("VV", "V"),                       # a second connection
    # surface: T = fields along the surface, W = fields of the big space
    "Dt": ("TT", "T"), "bt": ("TT", "T"), "Rt": ("TTT", "T"), "inc": ("T", "W"), "Db": ("TW", "W"),
    "Rb": ("TTW", "W"), "ii": ("TT", "W"), "gb": ("WW", "F"), "at": ("TF", "F"),
}
VARS = {**dict.fromkeys("xyzw", "V"), "f": "F", "h": "F", **dict.fromkeys(("r", "s", "t", "u"), "T"),
        **dict.fromkeys(("p", "q"), "W")}


def parse(text):
    """'D(x,y) - D(y,x)' -> [(1, atom), (-1, atom)]; names of one letter in
    VARS are variables (str), other names are constants (tuple)."""
    pos = 0
    text = text.replace(" ", "")

    def atom():
        nonlocal pos
        k = pos
        while pos < len(text) and (text[pos].isalnum() or text[pos] == "'"):
            pos += 1
        name = text[k:pos]
        if pos < len(text) and text[pos] == "(":
            args = []
            while text[pos] in "(,":
                pos += 1
                args.append(atom())
            pos += 1
            return (name, *args)
        return name if name in VARS else (name,)
    out, sign = [], 1
    while pos < len(text):
        if text[pos] in "+-":
            sign = 1 if text[pos] == "+" else -1
            pos += 1
        out.append((sign, atom()))
    return out


RULES = {k: parse(v) for k, v in {
    "metric_symm": "g(x,y) - g(y,x)",
    "metric_rule": "act(x,g(y,z)) - g(D(x,y),z) - g(y,D(x,z))",        # D respects the metric
    "torsion_free": "D(x,y) - D(y,x) - br(x,y)",
    "bracket_anti": "br(x,y) + br(y,x)",
    "jacobi": "br(x,br(y,z)) + br(y,br(z,x)) + br(z,br(x,y))",
    "bracket_act": "act(br(x,y),f) - act(x,act(y,f)) + act(y,act(x,f))",
    "curvature": "R(x,y,z) - D(x,D(y,z)) + D(y,D(x,z)) + D(br(x,y),z)",  # definition of R
    # functions as factors
    "D_sm_left": "D(sm(f,x),y) - sm(f,D(x,y))",
    "D_sm_right": "D(x,sm(f,y)) - sm(act(x,f),y) - sm(f,D(x,y))",
    "br_sm_right": "br(x,sm(f,y)) - sm(act(x,f),y) - sm(f,br(x,y))",
    "br_sm_left": "br(sm(f,x),y) + sm(act(y,f),x) - sm(f,br(x,y))",
}.items()}
SURFACE = {k: parse(v) for k, v in {
    "metric_symm_b": "gb(p,q) - gb(q,p)",
    "metric_rule_b": "at(r,gb(p,q)) - gb(Db(r,p),q) - gb(p,Db(r,q))",
    "torsion_free_t": "Dt(r,s) - Dt(s,r) - bt(r,s)",
    "split": "Db(r,inc(s)) - inc(Dt(r,s)) - ii(r,s)",           # tangent part + normal part
    "normal": "gb(ii(r,s),inc(t))",                              # the normal part is normal
    "curvature_t": "Rt(r,s,t) - Dt(r,Dt(s,t)) + Dt(s,Dt(r,t)) + Dt(bt(r,s),t)",
    "curvature_b": "Rb(r,s,p) - Db(r,Db(s,p)) + Db(s,Db(r,p)) + Db(bt(r,s),p)",
}.items()}

CORE = ["metric_symm", "metric_rule", "torsion_free", "bracket_anti", "jacobi", "bracket_act", "curvature"]
KILL = {"killing": "act(K,g(x,y)) - g(br(K,x),y) - g(x,br(K,y))"}
# name, Korean name, rules available, hypotheses, goal (all meaning "= 0")
THEOREMS = [
    ("curvature_anti", "곡률의 반대칭: R(x,y)z = −R(y,x)z", CORE, {}, "R(X,Y,Z) + R(Y,X,Z)"),
    ("geodesic_speed", "측지선을 따라 속력은 일정하다", CORE, {"geodesic": "D(C,C)"}, "act(C,g(C,C))"),
    ("parallel_angle", "평행이동은 길이와 각을 지킨다", CORE, {"par1": "D(C,P)", "par2": "D(C,Q)"}, "act(C,g(P,Q))"),
    ("parallel_flat", "모든 방향으로 평행한 장에서는 곡률이 0이다", CORE, {"par": "D(x,P)"}, "R(X,Y,P)"),
    ("hessian_symm", "헤세 행렬은 대칭이다", CORE, {"grad": "g(G,x) - act(x,phi)"}, "g(D(X,G),Y) - g(D(Y,G),X)"),
    ("killing_eq", "킬링 방정식", CORE, KILL, "g(D(X,K),Y) + g(D(Y,K),X)"),
    ("killing_conserved", "대칭마다 보존량이 있다(측지선 위의 뇌터·클레로 정리)", CORE, {**KILL, "geodesic": "D(C,C)"}, "act(C,g(K,C))"),
    ("killing_bracket", "두 킬링 장의 괄호도 킬링 장이다", CORE, {**KILL, "killing2": KILL["killing"].replace("K", "L")},
     "act(br(K,L),g(X,Y)) - g(br(br(K,L),X),Y) - g(X,br(br(K,L),Y))"),
    ("curvature_metric_anti", "곡률은 뒤의 두 칸에서도 반대칭이다", CORE, {}, "g(R(X,Y,Z),W) + g(R(X,Y,W),Z)"),
    ("bianchi1", "제1 비앙키 항등식", CORE, {}, "R(X,Y,Z) + R(Y,Z,X) + R(Z,X,Y)"),
    ("pair_symmetry", "곡률의 짝 대칭: ⟨R(x,y)z,w⟩ = ⟨R(z,w)x,y⟩", CORE, {}, "g(R(X,Y,Z),W) - g(R(Z,W,X),Y)"),
    ("ricci_symm", "리치 곡률의 대칭(기저 벡터 하나마다)", CORE, {}, "g(R(E,Y,Z),E) - g(R(E,Z,Y),E)"),
    ("bianchi2", "제2 비앙키 항등식", CORE, {},
     " + ".join(f"D({a},R({b},{c},W)) - R(D({a},{b}),{c},W) - R({b},D({a},{c}),W) - R({b},{c},D({a},W))"
                for a, b, c in ("XYZ", "YZX", "ZXY"))),
    ("koszul", "코쥘 공식: 접속은 거리만으로 정해진다", CORE, {},
     "g(D(X,Y),Z) + g(D(X,Y),Z) - act(X,g(Y,Z)) - act(Y,g(X,Z)) + act(Z,g(X,Y)) - g(br(X,Y),Z) + g(br(X,Z),Y) + g(br(Y,Z),X)"),
    ("levi_civita_unique", "리만 기하의 기본 정리 중 유일성: 레비치비타 접속은 하나뿐이다", CORE,
     {"metric_rule2": "act(x,g(y,z)) - g(D2(x,y),z) - g(y,D2(x,z))", "torsion_free2": "D2(x,y) - D2(y,x) - br(x,y)"},
     "g(D(X,Y),Z) - g(D2(X,Y),Z)"),
    ("jacobi_field", "야코비 방정식: 이웃한 측지선이 벌어지는 정도는 곡률이 정한다", CORE,
     {"geodesic": "D(C,C)", "variation": "br(C,J)"}, "D(C,D(C,J)) - R(C,J,C)"),
    ("jacobi_tangent", "야코비 장의 접선 성분은 일정한 빠르기로 변한다", CORE,
     {"geodesic": "D(C,C)", "variation": "br(C,J)"}, "act(C,act(C,g(J,C)))"),
    ("killing_second", "킬링 장의 두 번 미분은 곡률로 정해진다(코스탄트 공식)", CORE, KILL,
     "g(D(X,D(Y,K)),Z) - g(D(D(X,Y),K),Z) - g(R(X,K,Y),Z)"),
    ("tensor_first", "곡률은 첫 칸에서 텐서다: R(fx,y)z = f·R(x,y)z", list(RULES), {}, "R(sm(phi,X),Y,Z) - sm(phi,R(X,Y,Z))"),
    ("tensor_third", "곡률은 셋째 칸에서 텐서다: R(x,y)(fz) = f·R(x,y)z", list(RULES), {}, "R(X,Y,sm(phi,Z)) - sm(phi,R(X,Y,Z))"),
    ("weingarten", "바인가르텐 공식(법선이 기우는 정도 = 제2 기본형식)", list(SURFACE), {"unit_normal": "gb(N,inc(t))"},
     "gb(Db(A,N),inc(B)) + gb(N,ii(A,B))"),
    ("second_form_symm", "제2 기본형식은 대칭이다", list(SURFACE), {"torsion_free_b": "Db(r,inc(s)) - Db(s,inc(r)) - inc(bt(r,s))"},
     "ii(A,B) - ii(B,A)"),
    ("gauss", "가우스 방정식(가우스의 빼어난 정리의 핵심)", list(SURFACE), {},
     "gb(Rb(A,B,inc(C1)),inc(D1)) - gb(inc(Rt(A,B,C1)),inc(D1)) + gb(ii(B,C1),ii(A,D1)) - gb(ii(A,C1),ii(B,D1))"),
    ("codazzi", "코다치 방정식", list(SURFACE), {"unit_normal": "gb(N,inc(t))"},
     "gb(Rb(A,B,inc(C1)),N) - gb(Db(A,ii(B,C1)),N) + gb(ii(Dt(A,B),C1),N) + gb(ii(B,Dt(A,C1)),N)"
     " + gb(Db(B,ii(A,C1)),N) - gb(ii(Dt(B,A),C1),N) - gb(ii(A,Dt(B,C1)),N)"),
]
CONST = {"phi": "F", "N": "W", "A": "T", "B": "T", "C1": "T", "D1": "T"}


def kind(t):
    return VARS[t] if isinstance(t, str) else CONST.get(t[0], "V") if len(t) == 1 else SIG[t[0]][1]


def all_rules(names):
    return {n: (RULES | SURFACE)[n] for n in names}
