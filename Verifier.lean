import Construction
namespace Jogo.Verifier
open JogoDegree

/-- Certificate coefficient is p/d in units of the input denominator.
The support is the list of vertices marked 1 in an n-bit vector. -/
structure Term (V : Type) where
  support : List V
  p : Nat
  deriving DecidableEq

variable {V : Type} [DecidableEq V]
def valid (vs : List V) (t : Term V) :=
  !t.support.isEmpty && t.p > 0 && t.support.all vs.contains

def value (t : Term V) (i j : V) :=
  if t.support.contains i && t.support.contains j then t.p else 0

def check (vs : List V) (A : V → V → Nat) (q d : Nat) (ts : List (Term V)) :=
  decide (0 < d) && decide (ts.length ≤ q) && ts.all (valid vs) &&
    vs.all (fun i => vs.all (fun j => total ts (fun t => value t i j) == d * A i j))

def Feasible (A : V → V → Nat) (q : Nat) :=
  ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
    ∀ i j, total gs (fun g => g.value i j) = d * A i j

private def decode (vs : List V) (t : Term V) (ht : valid vs t) : Generator V where
  member := t.support.contains
  weight := t.p
  positive := by simpa [valid] using ((Bool.and_eq_true_iff.mp ht).1 |> Bool.and_eq_true_iff.mp).2
  nonempty := by
    have := ((Bool.and_eq_true_iff.mp ht).1 |> Bool.and_eq_true_iff.mp).1
    cases e : t.support with
    | nil => simp [e] at this
    | cons x xs => exact ⟨x,by simp [e]⟩

private def encode (vs : List V) (g : Generator V) : Term V :=
  ⟨vs.filter g.member, g.weight⟩

private theorem mappedTotal (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by simp [total,List.map_map,Function.comp_def]

theorem correctness (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat) (q : Nat) :
    Feasible A q ↔ ∃ d ts, check vs A q d ts = true := by
  constructor
  · rintro ⟨d,gs,hd,hq,eqn⟩
    refine ⟨d,gs.map (encode vs),?_⟩
    have ve (g : Generator V) : valid vs (encode vs g) = true := by
      obtain ⟨i,hi⟩ := g.nonempty
      have hmem : i ∈ vs.filter g.member := List.mem_filter.mpr ⟨allV i,hi⟩
      have hn : vs.filter g.member ≠ [] := fun h => by simp [h] at hmem
      simp [valid,encode,hn,g.positive,List.all_eq_true,allV]
    have vv (g : Generator V) (i j : V) : value (encode vs g) i j = g.value i j := by
      simp [encode,value,Generator.value,List.contains_iff_mem,allV]
    simp [check,hd,hq,List.all_eq_true,ve,mappedTotal,vv,eqn]
  · rintro ⟨d,ts,h⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hd,hq⟩,valids⟩,eqn⟩ := h
    let gs := ts.attach.map (fun t => decode vs t.val (valids t.val t.property))
    refine ⟨d,gs,hd,by simpa [gs] using hq,?_⟩
    intro i j
    rw [← eqn i (allV i) j (allV j)]
    simp [gs,mappedTotal,decode,Generator.value,value,total,List.map_subtype]

end Jogo.Verifier
