import GadgetBudget
namespace Jogo.Gadget
open JogoDegree

/-- Each occurrence in the input family has its own block of private vertices. -/
structure Block (V : Type) where
  elements : List V
  three : elements.length = 3
  rows : List Weighted

def active (b : Block V) := b.rows.any fun r =>
  internal.any (holds r.bits) && shared.any (holds r.bits)

private theorem blockCost (bs : List (Block V)) (d : Nat) (hd : 0 < d)
    (eqs : ∀ b ∈ bs, ∀ e ∈ internal, cover b.rows e = d) :
    6 * bs.length + (bs.filter active).length ≤ total bs (fun b => b.rows.length) := by
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    have tail := ih (fun s hs => eqs s (by simp [hs]))
    have eqb := eqs b (by simp)
    by_cases h : active b
    · have act : ∃ t ∈ b.rows, internal.any (holds t.bits) ∧ shared.any (holds t.bits) := by
        simpa [active,List.any_eq_true] using h
      have := sevenRequired b.rows d hd eqb act
      simp [total,h,List.filter_cons] at *; omega
    · have := sixRequired b.rows d hd eqb
      simp [total,h,List.filter_cons] at *; omega

private theorem slots (bs : List (Block V)) :
    (bs.flatMap Block.elements).length = 3 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih,b.three]; omega

/-- Remove one occurrence for each distinct universe element. The remainder
measures the slack in the coverage bound, including any repeated hits. -/
private theorem matchOccurrences [DecidableEq V] (u xs : List V) (nd : u.Nodup)
    (sub : ∀ x ∈ u, x ∈ xs) : ∃ rest, xs.Perm (u ++ rest) := by
  induction u generalizing xs with
  | nil => exact ⟨xs,by simp⟩
  | cons x u ih =>
    obtain ⟨hx,hu⟩ := List.nodup_cons.mp nd
    have mem := sub x (by simp)
    obtain ⟨rest,p⟩ := ih (xs.erase x) hu (by
      intro y hy
      have ne : y ≠ x := fun h => hx (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    exact ⟨rest,(List.perm_cons_erase mem).trans (p.cons x)⟩

/-- Given the partition of an EWCD support into gadget rows and outside
element edges, the selected input triples partition the universe exactly. -/
theorem partitionFromBlocks [DecidableEq V] (u : List V) (nd : u.Nodup)
    (nu : Nat) (size : u.length = 3 * nu) (bs : List (Block V)) (outside : List V)
    (d : Nat) (hd : 0 < d)
    (eqs : ∀ b ∈ bs, ∀ e ∈ internal, cover b.rows e = d)
    (covers : ∀ x ∈ u, x ∈ (bs.filter active).flatMap Block.elements ++ outside)
    (budget : total bs (fun b => b.rows.length) + outside.length ≤ 6 * bs.length + nu) :
    outside = [] ∧ (bs.filter active).length = nu ∧
      ((bs.filter active).flatMap Block.elements).Perm u := by
  obtain ⟨rest,p⟩ := matchOccurrences u _ nd covers
  have n := p.length_eq
  simp only [List.length_append,slots,size] at n
  have bounds := blockCost bs d hd eqs
  obtain ⟨oh,ac⟩ := saturation bs.length nu (bs.filter active).length outside.length
    (total bs (fun b => b.rows.length) + outside.length) (by omega) (by omega) budget
  have oz : outside = [] := List.length_eq_zero_iff.mp oh
  have rz : rest = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨oz,ac,by simpa [oz,rz] using p⟩
end Jogo.Gadget
