import GaugeCertificate
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace Jogo.GaugeGraph
open Jogo.Binary Jogo.FCC

/-- Scan the ordered pairs in row-major order. Retain the upper-triangular
representative of each edge. -/
def enumerate (a : Fin m → Fin m → Bool) : List (Fin m × Fin m) :=
  ((List.finRange (m*m)).map finProdFinEquiv.symm).filter
    (fun ij => decide (ij.1 < ij.2) && a ij.1 ij.2)

theorem memEnumerate (a : Fin m → Fin m → Bool) (i j : Fin m) :
    (i,j) ∈ enumerate a ↔ i < j ∧ a i j = true := by
  have all : (i,j) ∈ (List.finRange (m*m)).map finProdFinEquiv.symm :=
    List.mem_map.mpr ⟨finProdFinEquiv (i,j),finMem _,Equiv.symm_apply_apply _ _⟩
  simp [enumerate,all,List.mem_filter]

theorem enumerateUnique (a : Fin m → Fin m → Bool) : (enumerate a).Nodup :=
  ((List.nodup_finRange _).map finProdFinEquiv.symm.injective).filter _

theorem enumerateSize (a : Fin m → Fin m → Bool) : (enumerate a).length ≤ m*m := by
  unfold enumerate
  exact (List.length_filter_le _ _).trans (by simp)

def edgeAt (a : Fin m → Fin m → Bool) (i : Fin (enumerate a).length) : Fin m × Fin m :=
  (enumerate a)[i]

private theorem oriented (a : Fin m → Fin m → Bool) (i : Fin (enumerate a).length) :
    (edgeAt a i).1 < (edgeAt a i).2 ∧ a (edgeAt a i).1 (edgeAt a i).2 = true := by
  apply (memEnumerate a _ _).mp
  exact List.getElem_mem i.isLt

def executableGraph (a : Fin m → Fin m → Bool) : Graph m (enumerate a).length where
  left i := (edgeAt a i).1
  right i := (edgeAt a i).2
  different i := ne_of_lt (oriented a i).1
  unique i j he := by
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (List.nodup_iff_injective_get.mp (enumerateUnique a)) (Prod.ext h₁ h₂)
    · have h := (oriented a i).1
      change (edgeAt a i).1 = (edgeAt a j).2 at h₁
      change (edgeAt a i).2 = (edgeAt a j).1 at h₂
      rw [h₁,h₂] at h
      exact False.elim ((not_lt_of_ge (oriented a j).1.le) h)

theorem executableAdj (a : Fin m → Fin m → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) : adj (executableGraph a) = a := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [adj,List.any_eq_true]
  constructor
  · rintro ⟨e,_,h⟩
    have H := (oriented a e).2
    simp only [pair,decide_eq_true_eq,executableGraph] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact H
    · exact (sym _ _).trans H
  · intro h
    have witness (u v : Fin m) (hu : u < v) (ha : a u v = true) :
        ∃ e, edgeAt a e = (u,v) := by
      obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp ((memEnumerate a u v).mpr ⟨hu,ha⟩)
      exact ⟨⟨k,hk⟩,h⟩
    rcases lt_trichotomy i j with ht | rfl | ht
    · obtain ⟨e,he⟩ := witness i j ht h
      exact ⟨e,finMem e,by simp [pair,executableGraph,he]⟩
    · simp [diag] at h
    · obtain ⟨e,he⟩ := witness j i ht ((sym _ _).trans h)
      exact ⟨e,finMem e,by simp [pair,executableGraph,he]⟩


abbrev OutputVertex (a : Fin m → Fin m → Bool) := Vertex m (enumerate a).length

def degreeFields (a : Fin m → Fin m → Bool) (i : Fin m) : List Bits :=
  (List.finRange (enumerate a).length).map (fun e => [incident (executableGraph a) e i])

def diagonalBits (a : Fin m → Fin m → Bool) (i : Fin m) :=
  plus [true] (sum (degreeFields a i))

private theorem totalFin (n : Nat) (f : Fin n → Nat) :
    JogoDegree.total (List.finRange n) f = ∑ i, f i := by
  induction n with
  | zero => simp [JogoDegree.total]
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.finRange_succ]
    change f 0 + JogoDegree.total ((List.finRange n).map Fin.succ) f = _
    simp only [JogoDegree.total,List.map_map,Function.comp_def] at *
    rw [ih]

theorem diagonalBitsSpec (a : Fin m → Fin m → Bool) (i : Fin m) :
    val (diagonalBits a i) = 1+deg (executableGraph a) i := by
  have E := totalFin (enumerate a).length
    (fun e => (incident (executableGraph a) e i).toNat)
  simpa [diagonalBits,degreeFields,deg,plusSpec,sumSpec,val,List.map_map,Function.comp_def,JogoDegree.total] using
    E

def matrixBits (a : Fin m → Fin m → Bool) (i j : OutputVertex a) : Bits :=
  match i,j with
  | .inl u,.inl v => if u = v then diagonalBits a u else [a u v]
  | .inl u,.inr e | .inr e,.inl u => [incident (executableGraph a) e u]
  | .inr e,.inr f => [false,decide (e = f)]

theorem matrixBitsSpec (a : Fin m → Fin m → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (i j : OutputVertex a) :
    val (matrixBits a i j) = matrix (executableGraph a) i j := by
  cases i <;> cases j <;> simp only [matrixBits,matrix,executableAdj a sym diag]
  · split <;> simp [diagonalBitsSpec,val]
  · simp [val]
  · simp [val]
  · split <;> simp [val, *]

def variableThresholdBits (a : Fin m → Fin m → Bool) (t : Bits) : Bits :=
  plus (false :: Jogo.Serialized.encode (enumerate a).length (m*m))
    t

private theorem edgeFits (a : Fin m → Fin m → Bool) :
    (enumerate a).length < 2^(m*m) :=
  Nat.lt_of_le_of_lt (enumerateSize a) (Jogo.Serialized.smallPow _)

theorem variableThresholdSpec (a : Fin m → Fin m → Bool) (t : Bits) :
    val (variableThresholdBits a t) = 2*(enumerate a).length+val t := by
  simp [variableThresholdBits,plusSpec,val,Jogo.Serialized.encodeValue _ _ (edgeFits a)]

def fixedMatrixBits (a : Fin m → Fin m → Bool) (P : Bits) (i j : OutputVertex a) : Bits :=
  mul P (matrixBits a i j)

def fixedDenominatorBits (a : Fin m → Fin m → Bool) (Q t : Bits) : Bits :=
  mul Q (variableThresholdBits a t)

theorem executableVariable (a : Fin m → Fin m → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (t : Bits) (ht : 0 < val t) :
    (Cover a (val t) ↔ ScaledMember (fun i j => val (matrixBits a i j)) 1
      (val (variableThresholdBits a t)) 1) ∧
    ConeMember (fun i j => val (matrixBits a i j)) := by
  have h := variableCase (executableGraph a) (val t) (by omega)
  rw [executableAdj a sym diag] at h
  simp only [matrixBitsSpec a sym diag,variableThresholdSpec]
  exact ⟨h,conePromise _⟩

theorem executableFixed (a : Fin m → Fin m → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (t P Q : Bits) (ht : 0 < val t)
    (hP : 0 < val P) (hQ : 0 < val Q) :
    (Cover a (val t) ↔ ScaledMember (fun i j => val (fixedMatrixBits a P i j))
      (val (fixedDenominatorBits a Q t)) (val P) (val Q)) ∧
    ConeMember (fun i j => val (fixedMatrixBits a P i j)) := by
  have h := rationalFixedCase (executableGraph a) (val t) (val P) (val Q) (by omega) hP hQ
  rw [executableAdj a sym diag] at h
  simp only [fixedMatrixBits,fixedDenominatorBits,mulSpec,matrixBitsSpec a sym diag,variableThresholdSpec]
  exact ⟨h,fixedConePromise _ _ hP⟩


theorem matrixWidthBound (a : Fin m → Fin m → Bool) (i j : OutputVertex a) :
    (matrixBits a i j).length ≤ (enumerate a).length+2 := by
  have widths (v : Fin m) : (sum (degreeFields a v)).length ≤ 1+(enumerate a).length := by
    have H := sumWidth (degreeFields a v) 1 (by
      intro b hb
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
      simp)
    simpa [degreeFields] using H
  cases i <;> cases j <;> simp only [matrixBits]
  · split
    · rename_i u v h
      rw [diagonalBits,plusWidth]
      have := widths u
      simp only [List.length_cons,List.length_nil]
      omega
    · simp
  · simp
  · simp
  · simp

theorem variableThresholdWidth (a : Fin m → Fin m → Bool) (t : Bits) :
    (variableThresholdBits a t).length = max (m*m+1) t.length + 1 := by
  simp [variableThresholdBits,plusWidth]

def dense {m p : Nat} (f : Vertex m p → Vertex m p → Bits) : List (List Bits) :=
  let ids := (List.finRange (m+p)).map finSumFinEquiv.symm
  ids.map fun i => ids.map (f i)

theorem denseShape {m p : Nat} (f : Vertex m p → Vertex m p → Bits) :
    (dense f).length = m+p ∧ ∀ row ∈ dense f, row.length = m+p := by
  constructor
  · simp [dense]
  · intro row h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp

private theorem sumEach {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (bound : ∀ a ∈ xs, f a ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (bound a (by simp)) (ih (fun b hb => bound b (by simp [hb])))

def payload (rows : List (List Bits)) := (rows.map fun row => (row.map List.length).sum).sum

theorem payloadBound {m p : Nat} (f : Vertex m p → Vertex m p → Bits) (w : Nat)
    (bound : ∀ i j, (f i j).length ≤ w) :
    payload (dense f) ≤ (m+p)*((m+p)*w) := by
  have shape := denseShape f
  have rowBound (row : List Bits) (h : row ∈ dense f) : (row.map List.length).sum ≤ (m+p)*w := by
    have len := shape.2 row h
    rw [← len]
    apply sumEach
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact bound i j
  unfold payload
  simpa only [shape.1] using sumEach (dense f) (fun row => (row.map List.length).sum) ((m+p)*w) rowBound

theorem variablePayload (a : Fin m → Fin m → Bool) :
    payload (dense (matrixBits a)) ≤ (m+m*m)*((m+m*m)*(m*m+2)) := by
  have h := enumerateSize a
  exact Nat.le_trans (payloadBound _ _ (matrixWidthBound a))
    (Nat.mul_le_mul (Nat.add_le_add_left h _) (Nat.mul_le_mul (Nat.add_le_add_left h _) (by omega)))

theorem fixedPayload (a : Fin m → Fin m → Bool) (P : Bits) :
    payload (dense (fixedMatrixBits a P)) ≤ (m+m*m)*((m+m*m)*(P.length+m*m+2)) := by
  have h := enumerateSize a
  have hw (i j : OutputVertex a) : (fixedMatrixBits a P i j).length ≤ P.length+(enumerate a).length+2 := by
    simp [fixedMatrixBits,mulWidth]
    have := matrixWidthBound a i j
    omega
  exact Nat.le_trans (payloadBound _ _ hw)
    (Nat.mul_le_mul (Nat.add_le_add_left h _) (Nat.mul_le_mul (Nat.add_le_add_left h _) (by omega)))

/-- The diagonal dot product is a population count, plus a single addition. -/
def diagonalGates (a : Fin m → Fin m → Bool) (i : Fin m) :=
  sumGates (degreeFields a i) + addGates (max 1 (sum (degreeFields a i)).length)

theorem diagonalGatesBound (a : Fin m → Fin m → Bool) (i : Fin m) :
    diagonalGates a i ≤ 5*((enumerate a).length+1)*((enumerate a).length+1) := by
  have hi : ∀ bs ∈ degreeFields a i, List.length bs ≤ 1 := by
    intro bs h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp
  have s := sumGatesBound _ _ hi
  have w := sumWidth _ _ hi
  simp only [degreeFields,List.length_map,List.length_finRange] at s w
  unfold diagonalGates
  rw [addGatesExact]
  change sumGates (degreeFields a i) + 5*max 1 (sum (degreeFields a i)).length ≤ _
  change sumGates (degreeFields a i) ≤ _ at s
  change (sum (degreeFields a i)).length ≤ _ at w
  have h : max 1 (sum (degreeFields a i)).length ≤ (enumerate a).length+1 := by omega
  have z := Nat.add_le_add s (Nat.mul_le_mul_left 5 h)
  convert z using 1 <;> ring

/-- Arithmetic gates for the diagonal, the numerator multiplier, and
the two threshold operations. Comparisons, table access and loops
are charged separately in the schedule. -/
def baseEntryGates (a : Fin m → Fin m → Bool) (i j : OutputVertex a) :=
  match i,j with
  | .inl u,.inl v => if u = v then diagonalGates a u else 0
  | _,_ => 0

def fixedEntryGates (a : Fin m → Fin m → Bool) (P : Bits) (i j : OutputVertex a) :=
  baseEntryGates a i j + mulGates P.length (matrixBits a i j).length

theorem fixedEntryGatesBound (a : Fin m → Fin m → Bool) (P : Bits) (i j : OutputVertex a) :
    fixedEntryGates a P i j ≤ 5*(m*m+1)*(m*m+1) + 6*P.length*(P.length+m*m+2) := by
  have p := enumerateSize a
  have base : baseEntryGates a i j ≤ 5*(m*m+1)*(m*m+1) := by
    cases i <;> cases j <;> simp only [baseEntryGates] <;> try omega
    rename_i u v
    split
    · exact Nat.le_trans (diagonalGatesBound a u) (Nat.mul_le_mul (by omega) (by omega))
    · omega
  have w := matrixWidthBound a i j
  have mul := Nat.le_trans (mulGatesBound P.length (matrixBits a i j).length)
    (Nat.mul_le_mul_left (6*P.length) (show P.length+(matrixBits a i j).length ≤ P.length+m*m+2 by omega))
  exact Nat.add_le_add base mul


def budgetGates (a : Fin m → Fin m → Bool) (t : Bits) :=
  addGates (max (m*m+1) t.length)

def fixedBudgetGates (a : Fin m → Fin m → Bool) (Q t : Bits) :=
  budgetGates a t + mulGates Q.length (variableThresholdBits a t).length

theorem fixedBudgetGatesBound (a : Fin m → Fin m → Bool) (Q t : Bits) :
    fixedBudgetGates a Q t ≤ 5*(m*m+t.length+1) +
      6*Q.length*(Q.length+m*m+t.length+2) := by
  unfold fixedBudgetGates budgetGates
  rw [addGatesExact,variableThresholdWidth]
  apply Nat.add_le_add (by omega)
  exact (mulGatesBound ..).trans (Nat.mul_le_mul_left _ (by omega))

def arithmeticWork (a : Fin m → Fin m → Bool) (P Q t : Bits) :=
  let ids := (List.finRange (m+(enumerate a).length)).map finSumFinEquiv.symm
  ((ids.map fun i => (ids.map (fixedEntryGates a P i)).sum).sum) + fixedBudgetGates a Q t

def polynomialArithmetic (m p q t : Nat) :=
  (m+m*m)*((m+m*m)*(5*(m*m+1)*(m*m+1) + 6*p*(p+m*m+2))) +
    5*(m*m+t+1) + 6*q*(q+m*m+t+2)

theorem arithmeticBound (a : Fin m → Fin m → Bool) (P Q t : Bits) :
    arithmeticWork a P Q t ≤ polynomialArithmetic m P.length Q.length t.length := by
  let ids := (List.finRange (m+(enumerate a).length)).map finSumFinEquiv.symm
  let k := 5*(m*m+1)*(m*m+1) + 6*P.length*(P.length+m*m+2)
  have length : ids.length ≤ m+m*m := by simp [ids,enumerateSize]
  have row (i : OutputVertex a) : (ids.map (fixedEntryGates a P i)).sum ≤ (m+m*m)*k :=
    (sumEach _ _ _ (fun j _ => fixedEntryGatesBound a P i j)).trans (Nat.mul_le_mul_right _ length)
  have block := sumEach ids (fun i => (ids.map (fixedEntryGates a P i)).sum) ((m+m*m)*k) (fun i _ => row i)
  have H := block.trans (Nat.mul_le_mul_right _ length)
  have B := fixedBudgetGatesBound a Q t
  unfold polynomialArithmetic
  rw [Nat.add_assoc]
  exact Nat.add_le_add H B

/-- Uniform schedule on a dense input adjacency table. One enumeration
scans m² positions. A deliberately padded schedule allows recomputing
the enumeration for every endpoint lookup and re-scanning the graph for
every dense matrix entry. Each index, field copy or table probe is charged
a square in the combined width bound, allowing sequential table access.
Boolean arithmetic is charged separately. -/
def scheduledWork (a : Fin m → Fin m → Bool) (P Q t : Bits) :=
  let e := (enumerate a).length
  let width := m + m*m + P.length+Q.length+t.length+3
  (1 + (m+e)*(m+e)*(e+1))*((m*m+e+1)*width^2) + arithmeticWork a P Q t

def polynomialWork (m p q t : Nat) :=
  let width := m + m*m + p+q+t+3
  (1 + (m+m*m)*(m+m*m)*(m*m+1))*((2*(m*m)+1)*width^2) +
    polynomialArithmetic m p q t

theorem scheduleBound (a : Fin m → Fin m → Bool) (P Q t : Bits) :
    scheduledWork a P Q t ≤ polynomialWork m P.length Q.length t.length := by
  have ee := enumerateSize a
  have vv : m+(enumerate a).length ≤ m+m*m := by omega
  unfold scheduledWork polynomialWork
  apply Nat.add_le_add _ (arithmeticBound a P Q t)
  exact Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul vv vv) (by omega)) 1)
    (Nat.mul_le_mul (by omega) (Nat.le_refl _))

/-- The actual matrix fields in the executable construction, composed
with the same Cartesian-product graph as Proposition 2.2. -/
theorem executableCliqueFixed (a : Fin s → Fin s → Bool)
    (sym : ∀ i j, a i j = a j i) (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r)
    (hs : 1 < s) (P Q : Bits) (hP : 0 < val P) (hQ : 0 < val Q) :
    let b := indexedProduct a r
    let t := Jogo.Serialized.encode (s-1) s
    (CliqueOfSize a (r+1) ↔ ScaledMember (fun i j => val (fixedMatrixBits b P i j))
      (val (fixedDenominatorBits b Q t)) (val P) (val Q)) ∧
    ConeMember (fun i j => val (fixedMatrixBits b P i j)) := by
  dsimp only
  let b := indexedProduct a r
  let t := Jogo.Serialized.encode (s-1) s
  have ht : val t = s-1 :=
    Jogo.Serialized.encodeValue _ _ (Nat.lt_trans (by omega) (Jogo.Serialized.smallPow _))
  have red := executableFixed b (fun _ _ => productSymmetric a sym _ _)
    (fun i => by simp [b,indexedProduct,productAdj,diag]) t P Q (by omega) hP hQ
  rw [ht] at red
  exact ⟨(cliqueIffProductCover a r hr (by omega)).trans
    ((coverReindex finProdFinEquiv.symm (@productAdj s r a) (s-1)).trans red.1),red.2⟩

theorem executableCliqueVariable (a : Fin s → Fin s → Bool)
    (sym : ∀ i j, a i j = a j i) (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r)
    (hs : 1 < s) :
    let b := indexedProduct a r
    let t := Jogo.Serialized.encode (s-1) s
    (CliqueOfSize a (r+1) ↔ ScaledMember (fun i j => val (matrixBits b i j)) 1
      (val (variableThresholdBits b t)) 1) ∧ ConeMember (fun i j => val (matrixBits b i j)) := by
  dsimp only
  let b := indexedProduct a r
  let t := Jogo.Serialized.encode (s-1) s
  have ht : val t = s-1 :=
    Jogo.Serialized.encodeValue _ _ (Nat.lt_trans (by omega) (Jogo.Serialized.smallPow _))
  have red := executableVariable b (fun _ _ => productSymmetric a sym _ _)
    (fun i => by simp [b,indexedProduct,productAdj,diag]) t (by omega)
  rw [ht] at red
  exact ⟨(cliqueIffProductCover a r hr (by omega)).trans
    ((coverReindex finProdFinEquiv.symm (@productAdj s r a) (s-1)).trans red.1),red.2⟩


private theorem polynomialMono {m M p q t : Nat} (h : m ≤ M) :
    polynomialWork m p q t ≤ polynomialWork M p q t := by
  have sq : m*m ≤ M*M := Nat.mul_le_mul h h
  have v : m+m*m ≤ M+M*M := by omega
  have f : 5*(m*m+1)*(m*m+1) + 6*p*(p+m*m+2) ≤
      5*(M*M+1)*(M*M+1) + 6*p*(p+M*M+2) :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have g : polynomialArithmetic m p q t ≤ polynomialArithmetic M p q t := by
    unfold polynomialArithmetic
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul v (Nat.mul_le_mul v f)) (by omega))
      (Nat.mul_le_mul_left _ (by omega))
  unfold polynomialWork
  exact Nat.add_le_add (Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul v v) (by omega)) 1)
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))) g

/-- Charge construction of a dense table for the Cartesian product.
There are (sr)² positions, each obtained from two product indices
and at most one lookup in the source adjacency table. -/
def cliqueWork (a : Fin s → Fin s → Bool) (r : Nat) (P Q : Bits) :=
  (s*r)*(s*r)*(s+1)^2 +
    scheduledWork (indexedProduct a r) P Q (Jogo.Serialized.encode (s-1) s)

theorem cliqueWorkBound (a : Fin s → Fin s → Bool) (r : Nat) (hr : r ≤ s) (P Q : Bits) :
    cliqueWork a r P Q ≤ (s*s)*(s*s)*(s+1)^2 + polynomialWork (s*s) P.length Q.length s := by
  have h := Nat.mul_le_mul_left s hr
  have work := scheduleBound (indexedProduct a r) P Q (Jogo.Serialized.encode (s-1) s)
  rw [Jogo.Serialized.encodeLength] at work
  unfold cliqueWork
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h))
    (work.trans (polynomialMono h))

end Jogo.GaugeGraph
