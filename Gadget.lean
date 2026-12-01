import Std
/-! The nine vertices of a set gadget, in order, are
u,u',v,v',w,w',a,b,c. A vertex subset is a nine-bit natural number. -/
namespace Jogo.Gadget
abbrev Edge := Nat × Nat
def internal : List Edge :=
  [(6,7),(6,8),(7,8),(0,6),(0,7),(1,6),(2,6),(2,8),(3,8),(4,7),(4,8),(5,7)]
def shared : List Edge := [(0,1),(2,3),(4,5)]
def mask (xs : List Nat) := xs.foldl (fun m i => m ||| (1 <<< i)) 0
def holds (m : Nat) (e : Edge) := m.testBit e.1 && m.testBit e.2
def pairs := (List.range 9).flatMap fun i => ((List.range 9).filter (i < ·)).map (i, ·)
def clique (m : Nat) := pairs.all fun e => !holds m e || (internal ++ shared).contains e
def selected := [[0,1,6],[2,3,8],[4,5,7],[6,7,8],[0,7],[2,6],[4,8]].map mask
def idle := [[0,6,7],[2,6,8],[4,7,8],[1,6],[3,8],[5,7]].map mask
def hits (ms : List Nat) (e : Edge) := ms.countP (holds · e)
theorem modes :
    selected.length = 7 ∧ idle.length = 6 ∧ selected.all clique ∧ idle.all clique ∧
    internal.all (fun e => hits selected e == 1 && hits idle e == 1) ∧
    shared.all (fun e => hits selected e == 1 && hits idle e == 0) := by decide

def six : List Edge := [(1,6),(3,8),(5,7),(0,7),(2,6),(4,8)]
/-- One case for each active shared edge. The two forced supports are
the shared triangle and the opposite residual edge. -/
structure Case where
  triangle : Nat
  residual : Edge
  bridge : Nat
  busy : Edge
  five : List Edge
def cases : List Case := [
  ⟨mask [4,5,7], (4,8), mask [4,7,8], (4,7), [(1,6),(3,8),(0,7),(2,6),(7,8)]⟩,
  ⟨mask [0,1,6], (0,7), mask [0,6,7], (0,6), [(3,8),(5,7),(2,6),(4,8),(6,7)]⟩,
  ⟨mask [2,3,8], (2,6), mask [2,6,8], (2,8), [(5,7),(1,6),(4,8),(0,7),(6,8)]⟩]
def edgeMask (e : Edge) := mask [e.1,e.2]
def validCase (c : Case) (m : Nat) : Bool :=
  c.five.length == 5 && c.five.all internal.contains &&
  c.five.countP (holds m) ≤ 1 &&
  (!holds m c.residual || m == edgeMask c.residual || m == c.bridge) &&
  holds c.triangle c.busy && holds c.bridge c.busy &&
  c.triangle != c.bridge &&
  c.five.all (fun e => !holds c.triangle e && !holds (edgeMask c.residual) e)

def localCheck (m : Nat) :=
  !clique m || (six.countP (holds m) ≤ 1 &&
    (List.range 9).countP m.testBit ≤ 3 &&
    (!(internal.any (holds m) && shared.any (holds m)) || cases.any (fun c => c.triangle == m)) &&
    cases.all (fun c => validCase c m))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allMasks : (List.range 512).all localCheck = true := by decide

theorem localFacts (m : Nat) (hm : m < 512) : localCheck m = true :=
  List.all_eq_true.mp allMasks m (List.mem_range.mpr hm)

theorem forcedResidual (unit triangle bridge residual : Nat)
    (ht : 0 < triangle) (busy : triangle + bridge ≤ unit)
    (eqn : bridge + residual = unit) : 0 < residual := by omega

theorem saturation (m nu active outside total : Nat)
    (covered : 3 * nu ≤ 3 * active + outside)
    (localCosts : 6 * m + active + outside ≤ total)
    (budget : total ≤ 6 * m + nu) : outside = 0 ∧ active = nu := by omega

end Jogo.Gadget
