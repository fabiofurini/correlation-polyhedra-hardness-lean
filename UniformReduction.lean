import Inverse
import BinaryConstruction

namespace Jogo.Serialized
open Jogo.X3C Jogo.Binary

/-- Fixed-width little-endian encoding, with leading zeroes if needed. -/
def encode (x : Nat) : Nat → Bits
  | 0 => []
  | w+1 => decide (x % 2 = 1) :: encode (x / 2) w

@[simp] theorem encodeLength (x w : Nat) : (encode x w).length = w := by
  induction w generalizing x <;> simp [encode, *]

theorem encodeValue (x w : Nat) (h : x < 2^w) : val (encode x w) = x := by
  induction w generalizing x with
  | zero => simp at h; simp [encode,val]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at h
    have hh : x / 2 < 2^w := by omega
    by_cases b : x % 2 = 1 <;> simp [encode,val,b,ih _ hh] <;> omega

theorem smallPow (x : Nat) : x < 2^x := by
  induction x with
  | zero => decide
  | succ k h => rw [Nat.pow_succ]; omega

structure Instance where
  nu : Nat
  m : Nat
  triples : Triples (Fin (3*nu)) (Fin m)
  distinct : ∀ i a b, triples i a = triples i b → a = b

abbrev Vert (X : Instance) := Vertex (Fin (3*X.nu)) (Fin X.m)

def vertices (X : Instance) : List (Vert X) :=
  ((List.finRange (3*X.nu)).flatMap fun x => [Vertex.pub x false, Vertex.pub x true]) ++
    ((List.finRange X.m).flatMap fun i => (List.finRange 3).map (Vertex.priv i))

private theorem nodupFin (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.finRange_succ,List.Nodup,List.pairwise_map,Fin.succ_inj,ih]
    exact ⟨fun a h => (Fin.succ_ne_zero a h.symm).elim, ih⟩

theorem allVertices (X : Instance) (v : Vert X) : v ∈ vertices X := by
  cases v with
  | pub x b =>
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨x,finMem x,by cases b <;> simp⟩
  | priv i k =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,finMem i,List.mem_map.mpr ⟨k,finMem k,rfl⟩⟩

private theorem nodupBlocks (xs : List α) (f : α → List β) (nd : xs.Nodup)
    (localUnique : ∀ a, (f a).Nodup)
    (separate : ∀ a b, a ≠ b → ∀ v, v ∈ f a → v ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨localUnique a,ih hx,?_⟩
    intro v hv w hw h
    subst w
    obtain ⟨b,hb,hv'⟩ := List.mem_flatMap.mp hw
    exact separate a b (fun e => ha (e ▸ hb)) v hv hv'

theorem distinctVertices (X : Instance) : (vertices X).Nodup := by
  unfold vertices
  rw [List.Nodup,List.pairwise_append]
  refine ⟨nodupBlocks _ _ (nodupFin _) (fun _ => by simp) ?_,nodupBlocks _ _ (nodupFin _) ?_ ?_,?_⟩
  · intro i j h x
    simp; grind
  · intro i
    simpa [List.Nodup,List.pairwise_map] using nodupFin 3
  · intro i j h x
    simp [List.mem_map]
    grind
  · intro v hv w hw e
    subst w
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    simp at hu

def vertexCount (X : Instance) := 6*X.nu + 3*X.m

theorem verticesLength (X : Instance) : (vertices X).length = vertexCount X := by
  have count {α β : Type} (xs : List α) (f : α → List β) (k : Nat) (h : ∀ x, (f x).length = k) :
      (xs.flatMap f).length = k * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,h,ih,Nat.mul_succ,Nat.add_comm]
  unfold vertices vertexCount
  rw [List.length_append,count _ _ 2 (fun _ => rfl),count _ _ 3 (fun _ => by simp)]
  simp [← Nat.mul_assoc]

def edgeCount (X : Instance) := 12*X.m + 3*X.nu

def edges (X : Instance) := allEdges (List.finRange X.m) (List.finRange (3*X.nu))

theorem edgesLength (X : Instance) : (edges X).length = edgeCount X := by
  have privateCount (xs : List (Fin X.m)) :
      (privateEdges (U := Fin (3*X.nu)) xs).length = 12 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((Gadget.internal.map (EdgeId.owned x)) ++ privateEdges xs).length = _
      simp only [List.length_append,List.length_map,ih,List.length_cons,Nat.mul_succ]
      change 12 + 12 * xs.length = 12 * xs.length + 12
      omega
  simp [edges,allEdges,edgeCount,privateCount]

def entryWeight (X : Instance) : Vert X → Vert X → Nat :=
  weight X.triples (List.finRange X.m) (List.finRange (3*X.nu))

def ExactCover (X : Instance) : Prop :=
  ∃ choose : Fin X.m → Bool,
    (((List.finRange X.m).filter choose).flatMap (triple X.triples)).Perm
      (List.finRange (3*X.nu))

def targetBudget (X : Instance) := vertexCount X + (6*X.m+X.nu)

theorem instanceEquivalence (X : Instance) :
    ExactCover X ↔ RawCone (vertices X) 1 (entryWeight X) (targetBudget X) := by
  simpa [ExactCover,entryWeight,targetBudget,verticesLength] using
    exactCoverIffCone X.triples X.distinct (List.finRange X.m) finMem (nodupFin _)
      (List.finRange (3*X.nu)) finMem (nodupFin _) X.nu (by simp)
      (vertices X) (distinctVertices X) (allVertices X)


/-- The two vertex kinds have disjoint tags. Payloads for public vertices
are consecutive pairs and payloads for private vertices consecutive triples. -/
def vertexCode {X : Instance} : Vert X → Nat
  | .pub u b => 2 * u.val + b.toNat
  | .priv i k => 6 * X.nu + 3*i.val+k.val

theorem vertexCodeBound {X : Instance} (x : Vert X) : vertexCode x < vertexCount X := by
  cases x with
  | pub u b => have := u.isLt; cases b <;> simp [vertexCode,vertexCount] <;> omega
  | priv i k => have := i.isLt; have := k.isLt; simp [vertexCode,vertexCount]; omega

theorem vertexCodeInjective {X : Instance} (x y : Vert X) (h : vertexCode x = vertexCode y) :
    x = y := by
  cases x <;> cases y <;> simp only [vertexCode] at h
  · rename_i u b v c
    have hu : u.val = v.val := by cases b <;> cases c <;> simp at h <;> omega
    obtain rfl : u = v := Fin.ext hu
    cases b <;> cases c <;> simp_all
  · rename_i u b i k
    have := u.isLt
    cases b <;> simp at h <;> omega
  · rename_i i k u b
    have := u.isLt
    cases b <;> simp at h <;> omega
  · rename_i i k j l
    have := k.isLt
    have := l.isLt
    obtain rfl : i = j := Fin.ext (by omega)
    obtain rfl : k = l := Fin.ext (by omega)
    rfl

def vertexBits (X : Instance) (v : Vert X) := encode (vertexCode v) (vertexCount X)

theorem vertexBitsValue (X : Instance) (v : Vert X) : val (vertexBits X v) = vertexCode v :=
  encodeValue _ _ (Nat.lt_trans (vertexCodeBound v) (smallPow _))

def encodedEdges (X : Instance) : List (Bits × Bits) :=
  (edges X).map fun e =>
    let p := endpoints X.triples e
    (vertexBits X p.1,vertexBits X p.2)

def binaryWeight (X : Instance) (x y : Vert X) :=
  edgeListWeight (encodedEdges X) (vertexBits X x) (vertexBits X y)

theorem binaryWeightSpec (X : Instance) (x y : Vert X) :
    val (binaryWeight X x y) = entryWeight X x y := by
  rw [binaryWeight,edgeListWeightSpec,encodedEdges,List.countP_map]
  apply List.countP_congr
  intro e _
  have enc (u v : Vert X) : val (vertexBits X u) = val (vertexBits X v) ↔ u = v := by
    rw [vertexBitsValue,vertexBitsValue]
    exact ⟨vertexCodeInjective u v,congrArg _⟩
  simp [Function.comp_def,enc,pairMatches]
  constructor <;> intro h <;> rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> first | exact Or.inl ⟨h₁.symm,h₂.symm⟩ | exact Or.inr ⟨h₁.symm,h₂.symm⟩

structure Output where
  dimension : Nat
  numerator : List (List Bits)
  threshold : Bits

def build (X : Instance) : Output :=
  let es := encodedEdges X
  let w := fun x y => edgeListWeight es (vertexBits X x) (vertexBits X y)
  ⟨vertexCount X,
    (vertices X).map fun x =>
      let entries := (vertices X).map fun y => if x = y then [] else w x y
      let diag := plus [true] (sum entries)
      (vertices X).map fun y => if x = y then diag else w x y,
    budgetBits (encode (vertexCount X) (vertexCount X)) (encode X.m X.m) (encode X.nu X.nu)⟩

theorem buildSpec (X : Instance) :
    ((build X).numerator.map (List.map val)) = target (vertices X) 1 (entryWeight X) ∧
      val (build X).threshold = targetBudget X := by
  constructor
  · simp only [build,target,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    apply List.map_congr_left
    intro y _
    change val (if x = y then plus [true] (sum ((vertices X).map fun z =>
      if x = z then [] else binaryWeight X x z)) else binaryWeight X x y) = _
    have eqn (z : Vert X) : val (if x = z then [] else binaryWeight X x z) =
        if x = z then 0 else entryWeight X x z := by split <;> simp [binaryWeightSpec,val]
    split <;> simp_all [binaryWeightSpec,plusSpec,sumSpec,Jogo.degree,JogoDegree.total,List.map_map,Function.comp_def,val]
  · simp [build,budgetBitsSpec,encodeValue,smallPow,targetBudget]


/-- The two counts use unary prefixes ending in a zero. The triple labels
are binary fields. The explicit universe size keeps dense output polynomial
even for instances with isolated elements. -/
def readPrefix : Bits → Option (Nat × Bits)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (readPrefix xs).map fun (n,rest) => (n+1,rest)

def header (x : Nat) := List.replicate x true ++ [false]

theorem prefixHeader (x : Nat) (rest : Bits) : readPrefix (header x ++ rest) = some (x,rest) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change (readPrefix (header x ++ rest)).map _ = _
    rw [ih]; rfl

theorem prefixLength {bits rest : Bits} {x : Nat} (h : readPrefix bits = some (x,rest)) :
    x + 1 + rest.length = bits.length := by
  induction bits generalizing x rest with
  | nil => simp [readPrefix] at h
  | cons b bs ih =>
    cases b
    · simp [readPrefix] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Nat.add_comm]
    · cases e : readPrefix bs with
      | none => simp [readPrefix,e] at h
      | some p =>
        obtain ⟨y,tail⟩ := p
        simp [readPrefix,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have := ih e
        simp; omega

def readLabel (nu : Nat) (bits : Bits) : Option (Fin (3*nu) × Bits) :=
  if 3*nu ≤ bits.length then
    let x := val (bits.take (3*nu))
    if h : x < 3*nu then some (⟨x,h⟩,bits.drop (3*nu)) else none
  else none

def readRows (nu : Nat) : (m : Nat) → Bits → Option ((Fin m → Fin 3 → Fin (3*nu)) × Bits)
  | 0, bits => some (Fin.elim0,bits)
  | m+1, bits => do
    let (a,t) ← readLabel nu bits
    let (b,t) ← readLabel nu t
    let (c,t) ← readLabel nu t
    let (tail,t) ← readRows nu m t
    let triple : Fin 3 → Fin (3*nu) := fun j => if j.val = 0 then a else if j.val = 1 then b else c
    pure (Fin.cases triple tail,t)

def parse (bits : Bits) : Option Instance := do
  let (nu,tail) ← readPrefix bits
  let (m,payload) ← readPrefix tail
  let (T,rest) ← readRows nu m payload
  if rest.isEmpty then
    if h : ∀ i a b, T i a = T i b → a = b then some ⟨nu,m,T,h⟩ else none
  else none

def run (bits : Bits) : Option Output := (parse bits).map build

theorem parsedCounts {bits : Bits} {X : Instance} (ok : parse bits = some X) :
    X.nu + X.m + 2 ≤ bits.length := by
  unfold parse at ok
  cases h₁ : readPrefix bits with
  | none => simp [h₁] at ok
  | some p =>
    obtain ⟨nu,tail⟩ := p
    simp [h₁] at ok
    cases h₂ : readPrefix tail with
    | none => simp [h₂] at ok
    | some p =>
      obtain ⟨m,payload⟩ := p
      simp [h₂] at ok
      cases h₃ : readRows nu m payload with
      | none => simp [h₃] at ok
      | some result =>
        obtain ⟨T,rest⟩ := result
        simp [h₃] at ok
        obtain ⟨_,_,rfl⟩ := ok
        have := prefixLength h₁
        have := prefixLength h₂
        change nu + m + 2 ≤ bits.length
        omega

theorem serializedSpec {bits : Bits} {X : Instance} (ok : parse bits = some X) :
    run bits = some (build X) ∧
    ((build X).numerator.map (List.map val)) = target (vertices X) 1 (entryWeight X) ∧
    val (build X).threshold = targetBudget X ∧
    (ExactCover X ↔ RawCone (vertices X) 1 (entryWeight X) (val (build X).threshold)) := by
  obtain ⟨mat,budget⟩ := buildSpec X
  refine ⟨by simp [run,ok],mat,budget,?_⟩
  rw [budget]
  exact instanceEquivalence X


def labels (nu : Nat) : (m : Nat) → Triples (Fin (3*nu)) (Fin m) → Bits
  | 0, _ => []
  | m+1, T => encode (T 0 0).val (3*nu) ++ encode (T 0 1).val (3*nu) ++
      encode (T 0 2).val (3*nu) ++ labels nu m (fun i => T i.succ)

def serialize (X : Instance) := header X.nu ++ (header X.m ++ labels X.nu X.m X.triples)

private theorem readEncoded (nu : Nat) (x : Fin (3*nu)) (bits : Bits) :
    readLabel nu (encode x.val (3*nu) ++ bits) = some (x,bits) := by
  have eq := encodeLength x.val (3*nu)
  have he := encodeValue x.val (3*nu) (Nat.lt_trans x.isLt (smallPow _))
  have ht : (encode x.val (3*nu) ++ bits).take (3*nu) = encode x.val (3*nu) := by
    conv => lhs; congr; rw [← eq]
    simp
  have hd : (encode x.val (3*nu) ++ bits).drop (3*nu) = bits := by
    conv => lhs; congr; rw [← eq]
    simp
  simp [readLabel,ht,hd,he,x.isLt]

private theorem readLabels (nu m : Nat) (T : Triples (Fin (3*nu)) (Fin m)) (rest : Bits) :
    readRows nu m (labels nu m T ++ rest) = some (T,rest) := by
  induction m with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Fin 3 → Fin (3*nu)) = T := by funext i; exact Fin.elim0 i
    simp [readRows,labels,h]
  | succ m ih =>
    simp [labels,List.append_assoc,readRows,readEncoded,ih]
    congr 2
    funext j k
    refine Fin.cases ?_ (fun _ => rfl) j
    have e : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases e k with rfl|rfl|rfl <;> rfl

theorem parseSerialize (X : Instance) : parse (serialize X) = some X := by
  have h := readLabels X.nu X.m X.triples []
  simp only [List.append_nil] at h
  simpa [parse,serialize,prefixHeader,h] using X.distinct

theorem serializeLength (X : Instance) :
    (serialize X).length = X.nu + X.m + 2 + 9*X.nu*X.m := by
  have h (m : Nat) (T : Triples (Fin (3*X.nu)) (Fin m)) :
      (labels X.nu m T).length = 9*X.nu*m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [labels,List.length_append,encodeLength,ih,Nat.mul_succ]
      omega
  simp [serialize,header,h]
  omega


/-- The diagonal and off-diagonal entries share a common width bound. -/
theorem weightWidth (X : Instance) (x y : Vert X) :
    (binaryWeight X x y).length ≤ 1 + edgeCount X := by
  have h := sumWidth ((encodedEdges X).map fun e => [edgeHit (vertexBits X x) (vertexBits X y) e]) 1 (by
    intro b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    simp)
  simpa [binaryWeight,edgeListWeight,encodedEdges,edgesLength] using h

def entryWidth (X : Instance) := edgeCount X + vertexCount X + 2

theorem matrixWidth (X : Instance) (row : List Bits) (hr : row ∈ (build X).numerator)
    (b : Bits) (hb : b ∈ row) : b.length ≤ entryWidth X := by
  unfold build at hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  by_cases h : x = y
  · have H := sumWidth ((vertices X).map fun z => if x = z then [] else binaryWeight X x z)
        (1+edgeCount X) (by
      intro c hc
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
      split
      · simp
      · exact weightWidth X x z)
    simp only [List.length_map,verticesLength] at H
    unfold binaryWeight at H
    change (if x = y then plus [true] (sum _) else binaryWeight X x y).length ≤ _
    rw [if_pos h,plusWidth]
    simp only [List.length_cons,List.length_nil]
    unfold entryWidth
    omega
  · have hh := weightWidth X x y
    change (if x = y then _ else binaryWeight X x y).length ≤ _
    rw [if_neg h]
    unfold entryWidth
    omega

def thresholdWidth (X : Instance) := vertexCount X + X.m + X.nu + 5

theorem thresholdFits (X : Instance) : (build X).threshold.length ≤ thresholdWidth X := by
  simp only [build,budgetBits,plusWidth,mulWidth,encodeLength,List.length_cons,List.length_nil]
  unfold thresholdWidth
  omega

/-- All output fields are self-delimiting. The denominator is implicitly one.
The dimension determines the number of row-major matrix entries. -/
def wireOutput (o : Output) : Bits :=
  header o.dimension ++ (header o.threshold.length ++ o.threshold) ++
    (o.numerator.flatMap fun row => row.flatMap fun b => header b.length ++ b)

def wireRun (bits : Bits) : Option Bits := (run bits).map wireOutput

private theorem listSizeBound (xs : List α) (f : α → Bits) (w : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ w) :
    (xs.flatMap f).length ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have H := Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using H

def wireSizeBound (X : Instance) :=
  vertexCount X + 2*thresholdWidth X + 2 +
    vertexCount X * (vertexCount X * (2*entryWidth X+1))

theorem wireSize (X : Instance) : (wireOutput (build X)).length ≤ wireSizeBound X := by
  have rowLength (row : List Bits) (hr : row ∈ (build X).numerator) :
      row.length = vertexCount X := by
    unfold build at hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    simp [verticesLength]
  have matrixLen : (build X).numerator.length = vertexCount X := by simp [build,verticesLength]
  have rows := listSizeBound (build X).numerator (fun row => row.flatMap fun b => header b.length ++ b)
    (vertexCount X * (2*entryWidth X+1)) (by
      intro row hr
      have hh := listSizeBound row (fun b => header b.length ++ b) (2*entryWidth X+1) (by
        intro b hb
        have := matrixWidth X row hr b hb
        simp [header]; omega)
      simpa only [rowLength row hr] using hh)
  rw [matrixLen] at rows
  have h := thresholdFits X
  unfold wireOutput wireSizeBound
  simp only [header,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  rw [show (build X).dimension = vertexCount X from rfl]
  let size := ((build X).numerator.flatMap fun row => row.flatMap fun b => header b.length ++ b).length
  change size ≤ vertexCount X * (vertexCount X * (2*entryWidth X+1)) at rows
  change vertexCount X + 1 + ((build X).threshold.length + 1 + (build X).threshold.length) + size ≤ _
  omega

theorem wireRunSpec (X : Instance) :
    wireRun (serialize X) = some (wireOutput (build X)) ∧
    (ExactCover X ↔ RawCone (vertices X) 1 (entryWeight X) (val (build X).threshold)) := by
  obtain ⟨runEq,_,_,correct⟩ := serializedSpec (parseSerialize X)
  exact ⟨by simp [wireRun,runEq],correct⟩


def putField (b : Bits) : Bits := header b.length ++ b

def getField (bits : Bits) : Option (Bits × Bits) := do
  let (w,tail) ← readPrefix bits
  if w ≤ tail.length then some (tail.take w, tail.drop w) else none

private theorem getPut (b rest : Bits) : getField (putField b ++ rest) = some (b,rest) := by
  simp [getField,putField,List.append_assoc,prefixHeader]

def getFields : Nat → Bits → Option (List Bits × Bits)
  | 0, bits => some ([],bits)
  | k+1, bits => do
    let (b,tail) ← getField bits
    let (bs,rest) ← getFields k tail
    return (b::bs,rest)

private theorem getFieldsPut (bs : List Bits) (rest : Bits) :
    getFields bs.length (bs.flatMap putField ++ rest) = some (bs,rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [getFields,List.append_assoc,getPut,ih]

def getMatrix (n : Nat) : Nat → Bits → Option (List (List Bits) × Bits)
  | 0, bits => some ([],bits)
  | k+1, bits => do
    let (row,tail) ← getFields n bits
    let (rows,rest) ← getMatrix n k tail
    return (row::rows,rest)

private theorem getMatrixPut (n : Nat) (rows : List (List Bits)) (rest : Bits)
    (shape : ∀ row ∈ rows, row.length = n) :
    getMatrix n rows.length (rows.flatMap (·.flatMap putField) ++ rest) = some (rows,rest) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have len := shape row (by simp)
    have h := ih (fun r hr => shape r (by simp [hr]))
    have first := getFieldsPut row (rows.flatMap (·.flatMap putField) ++ rest)
    rw [len] at first
    simp [List.append_assoc,getMatrix,first,h]

def decodeOutput (bits : Bits) : Option Output := do
  let (n,tail) ← readPrefix bits
  let (threshold,tail) ← getField tail
  let (matrix,rest) ← getMatrix n n tail
  if rest.isEmpty then some ⟨n,matrix,threshold⟩ else none

theorem decodeWire (X : Instance) : decodeOutput (wireOutput (build X)) = some (build X) := by
  let o := build X
  have nrows : o.numerator.length = o.dimension := by simp [o,build,verticesLength]
  have ncols : ∀ row ∈ o.numerator, List.length row = o.dimension := by
    intro row hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    simp [o,build,verticesLength]
  have mat := getMatrixPut o.dimension o.numerator [] ncols
  rw [nrows] at mat
  simp only [List.append_nil] at mat
  change decodeOutput (header o.dimension ++ putField o.threshold ++ o.numerator.flatMap (·.flatMap putField)) = _
  rw [List.append_assoc]
  simp [decodeOutput,prefixHeader,getPut,mat,o]


def Output.binaryEntry (o : Output) (i j : Fin o.dimension) : Bits :=
  ((o.numerator[i.val]?).getD [])[j.val]?.getD []

def Output.Yes (o : Output) : Prop :=
  Verifier.Feasible (fun i j => val (o.binaryEntry i j)) (val o.threshold)

private def vertexAt (X : Instance) (i : Fin (build X).dimension) : Vert X :=
  (vertices X)[i.val]'(by rw [verticesLength]; exact i.isLt)

private theorem vertexAtSurj (X : Instance) (v : Vert X) : ∃ i, vertexAt X i = v := by
  obtain ⟨i,hi,eqn⟩ := List.mem_iff_getElem.mp (allVertices X v)
  exact ⟨⟨i,by rw [verticesLength] at hi; exact hi⟩,eqn⟩

private theorem nodupGet {α : Type} (xs : List α) (nd : xs.Nodup)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (eq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    cases i <;> cases j
    · rfl
    · have h := List.getElem_mem (l := xs) (n := ‹Nat›) ( by simpa using hj)
      simp at eq
      exact False.elim (nx (eq.symm ▸ h))
    · have h := List.getElem_mem (l := xs) (n := ‹Nat›) ( by simpa using hi)
      simp at eq
      exact False.elim (nx (eq ▸ h))
    · apply congrArg Nat.succ
      exact ih nt _ _ (by simpa using hi) (by simpa using hj) (by simpa using eq)

private theorem vertexAtInj (X : Instance) (i j : Fin (build X).dimension)
    (eq : vertexAt X i = vertexAt X j) : i = j :=
  Fin.ext (nodupGet (vertices X) (distinctVertices X) _ _ _ _ eq)

private theorem decodedEntry (X : Instance) (i j : Fin (build X).dimension) :
    val ((build X).binaryEntry i j) =
      let x := vertexAt X i
      let y := vertexAt X j
      if x = y then 1 + degree (vertices X) (entryWeight X) x else entryWeight X x y := by
  have H := (buildSpec X).1
  let a : Fin (vertices X).length := ⟨i.val,by rw [verticesLength]; exact i.isLt⟩
  let b : Fin (vertices X).length := ⟨j.val,by rw [verticesLength]; exact j.isLt⟩
  have E := targetEntry (vertices X) 1 (entryWeight X) a b
  have mat (o : Output) (i j : Fin o.dimension) :
      val (o.binaryEntry i j) = ((((o.numerator.map (List.map val))[i.val]?).getD [])[j.val]?).getD 0 := by
    unfold Output.binaryEntry
    rw [List.getElem?_map]
    cases h : o.numerator[i.val]? with
    | none => simp [val]
    | some row =>
      simp only [Option.map_some,Option.getD_some,List.getElem?_map]
      cases h' : row[j.val]? <;> simp [val,h']
  rw [mat,H]
  change ((((target (vertices X) 1 (entryWeight X))[a.val]?).getD [])[b.val]?).getD 0 = _
  have ha : a.val < (target (vertices X) 1 (entryWeight X)).length := by simpa [target] using a.isLt
  have R := List.getElem?_eq_getElem (l := target (vertices X) 1 (entryWeight X)) ha
  rw [R,Option.getD_some,E]
  rfl

private def remap {V W : Type} (f : W → V) (surj : ∀ v, ∃ w, f w = v)
    (g : Generator V) : Generator W :=
  ⟨⟨g.member ∘ f,g.weight⟩,g.positive,by
    obtain ⟨v,hv⟩ := g.nonempty
    obtain ⟨w,rfl⟩ := surj v
    exact ⟨w,hv⟩⟩

private theorem remapSum {V W : Type} (f : W → V) (surj : ∀ v, ∃ w, f w = v)
    (gs : List (Generator V)) (i j : W) :
    JogoDegree.total (gs.map (remap f surj)) (fun g => g.value i j) =
      JogoDegree.total gs (fun g => g.value (f i) (f j)) := by
  simp only [JogoDegree.total,List.map_map,Function.comp_def]
  rfl

theorem decodedFeasibility (X : Instance) (q : Nat) :
    RawCone (vertices X) 1 (entryWeight X) q ↔
      Verifier.Feasible (fun i j => val ((build X).binaryEntry i j)) q := by
  classical
  unfold RawCone Verifier.Feasible
  constructor
  · rintro ⟨d,gs,hd,hq,eqn⟩
    refine ⟨d,gs.map (remap (vertexAt X) (vertexAtSurj X)),hd,by simpa using hq,?_⟩
    intro i j
    rw [remapSum,eqn]
    dsimp only
    rw [decodedEntry]
    split <;> simp_all
  · rintro ⟨d,gs,hd,hq,eqn⟩
    let inv : Vert X → Fin (build X).dimension := fun v => Classical.choose (vertexAtSurj X v)
    have r (v : Vert X) : vertexAt X (inv v) = v := Classical.choose_spec (vertexAtSurj X v)
    have l (i : Fin (build X).dimension) : inv (vertexAt X i) = i := vertexAtInj X _ _ (r _)
    have surj (i : Fin (build X).dimension) : ∃ v, inv v = i := ⟨_,l i⟩
    refine ⟨d,gs.map (remap inv surj),hd,by simpa using hq,?_⟩
    intro x y
    rw [remapSum,eqn]
    dsimp only
    rw [decodedEntry,r,r]
    split <;> simp_all

theorem decodedCorrect (X : Instance) : ExactCover X ↔ (build X).Yes := by
  unfold Output.Yes
  rw [(buildSpec X).2]
  exact (instanceEquivalence X).trans (decodedFeasibility X _)

def SourceYes (s : Bits) : Prop := ∃ X, parse s = some X ∧ ExactCover X

def TargetYes (t : Bits) : Prop := ∃ o, decodeOutput t = some o ∧ o.Yes

/-- The reduction is total. The empty string is rejected by the target parser. -/
def reduce (s : Bits) : Bits := (wireRun s).getD []

theorem reductionCorrect (s : Bits) : SourceYes s ↔ TargetYes (reduce s) := by
  unfold SourceYes TargetYes reduce wireRun run
  cases h : parse s with
  | none => simp [decodeOutput,readPrefix]
  | some X => simp [decodeWire,decodedCorrect]

private theorem endpointsDistinct (X : Instance) (e : EdgeId (Fin (3*X.nu)) (Fin X.m))
    (h : e ∈ edges X) : (endpoints X.triples e).1 ≠ (endpoints X.triples e).2 := by
  cases e with
  | element x => simp [endpoints]
  | owned i e =>
    obtain ⟨_,he⟩ := (ownedMem ..).mp h
    obtain ⟨a,_,b⟩ := internalShape e he
    have fst : e.1 < 9 := by omega
    intro eq
    have Eq := congrArg Fin.val (embedInjective X.triples X.distinct i eq)
    simp [Jogo.X3C.coord,Nat.mod_eq_of_lt fst,Nat.mod_eq_of_lt b] at Eq
    omega

private def weightedEdges (X : Instance) : List (Jogo.Edge (Vert X)) :=
  (edges X).attach.map fun e =>
    ⟨(endpoints X.triples e.val).1,(endpoints X.triples e.val).2,
      endpointsDistinct X e.val e.property,1,by decide⟩

private theorem edgeMass (X : Instance) (x y : Vert X) (ne : x ≠ y) :
    graphWeight (weightedEdges X) x y = entryWeight X x y := by
  simp only [graphWeight,ne,if_false,mass,weightedEdges,JogoDegree.total,List.map_map,Function.comp_def]
  have term (t : {e // e ∈ edges X}) :
      entry (Jogo.Edge.atom ⟨(endpoints X.triples t.val).1,(endpoints X.triples t.val).2,
        endpointsDistinct X t.val t.property,1,by decide⟩) x y =
      (pairMatches x y (endpoints X.triples t.val)).toNat := by
    have ne' := endpointsDistinct X t.val t.property
    unfold entry Jogo.Edge.atom pairMatches
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp_all [Bool.toNat] <;> grind
  simp only [term,List.map_subtype,List.unattach_attach]
  change ((edges X).map (fun e => (pairMatches x y (endpoints X.triples e)).toNat)).sum =
    (edges X).countP (fun e => pairMatches x y (endpoints X.triples e))
  generalize edges X = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    cases h : pairMatches x y (endpoints X.triples e) <;> simp [h,Nat.add_comm]

/-- Every produced matrix belongs to the cone, including the images of
valid NO instances. The witness uses the edges and all singleton vertices. -/
theorem validTarget (X : Instance) :
    Verifier.Feasible (fun i j => val ((build X).binaryEntry i j)) (vertexCount X + edgeCount X) := by
  apply (decodedFeasibility X _).mp
  have P := rawPromise (vertices X) (distinctVertices X) (allVertices X) 1 (by decide) (weightedEdges X)
  have size : (weightedEdges X).length = edgeCount X := by simp [weightedEdges,edgesLength]
  rw [verticesLength,size] at P
  obtain ⟨d,gs,hd,hq,eqn⟩ := P
  refine ⟨d,gs,hd,hq,?_⟩
  intro i j
  rw [eqn]
  by_cases ne : i = j
  · subst j
    have h : degree (vertices X) (graphWeight (weightedEdges X)) i =
        degree (vertices X) (entryWeight X) i := by
      unfold degree JogoDegree.total
      congr 1
      apply List.map_congr_left
      intro x _
      by_cases hx : i = x <;> simp [hx,edgeMass]
    simp [h]
  · simp [ne,edgeMass X i j ne]


theorem targetEntryWidth (X : Instance) (i j : Fin (build X).dimension) :
    ((build X).binaryEntry i j).length ≤ entryWidth X := by
  unfold Output.binaryEntry
  cases h : (build X).numerator[i.val]? with
  | none => simp
  | some row =>
    simp only [Option.getD_some]
    cases h' : row[j.val]? with
    | none => simp
    | some b =>
      simp only [Option.getD_some]
      exact matrixWidth X row (List.mem_of_getElem? h) b (List.mem_of_getElem? h')

end Jogo.Serialized
