import GlobalCover
namespace Jogo.X3C

/-- Two public vertices per element and three private vertices per indexed triple. -/
inductive Vertex (U I : Type)
  | pub : U → Bool → Vertex U I
  | priv : I → Fin 3 → Vertex U I
  deriving DecidableEq

variable {U I : Type}
abbrev Triples (U I : Type) := I → Fin 3 → U

def embed (T : Triples U I) (i : I) (v : Fin 9) : Vertex U I :=
  if h : v.val < 6 then .pub (T i ⟨v.val / 2,by omega⟩) (decide (v.val % 2 = 1))
  else .priv i ⟨v.val - 6,by omega⟩

theorem embedInjective (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) {a b : Fin 9} (h : embed T i a = embed T i b) : a = b := by
  unfold embed at h
  split at h <;> split at h
  · simp only [Vertex.pub.injEq,decide_eq_decide] at h
    obtain ⟨he,hp⟩ := h
    have hi := congrArg Fin.val (inj i _ _ he)
    dsimp at hi
    apply Fin.ext; omega
  · contradiction
  · contradiction
  · simp at h; apply Fin.ext; omega

def PrivateEdge (T : Triples U I) (i : I) (x y : Vertex U I) :=
  ∃ a b : Fin 9, (a.val,b.val) ∈ Jogo.Gadget.internal ∧
    ((embed T i a = x ∧ embed T i b = y) ∨ (embed T i a = y ∧ embed T i b = x))

def Adj (T : Triples U I) (x y : Vertex U I) :=
  (∃ u s, x = Vertex.pub u s ∧ y = Vertex.pub u (!s)) ∨ ∃ i, PrivateEdge T i x y

private theorem privateOwner (T : Triples U I) (i j : I) (a : Fin 9) (k : Fin 3)
    (h : embed T j a = Vertex.priv i k) : j = i := by
  unfold embed at h
  split at h <;> simp_all

theorem privateNeighbor (T : Triples U I) (i : I) (k : Fin 3) (y : Vertex U I)
    (h : Adj T (.priv i k) y) : ∃ v, embed T i v = y := by
  rcases h with ⟨_,_,h,_⟩ | ⟨j,a,b,_,h⟩
  · contradiction
  · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · obtain rfl := privateOwner T i j a k ha
      exact ⟨b,hb⟩
    · obtain rfl := privateOwner T i j b k hb
      exact ⟨a,ha⟩

theorem privateCliqueLocal (T : Triples U I) (i : I) (k : Fin 3) (C : Vertex U I → Prop)
    (hc : C (.priv i k)) (cl : ∀ x y, C x → C y → x ≠ y → Adj T x y) :
    ∀ x, C x → ∃ v, embed T i v = x := by
  intro x hx
  by_cases h : Vertex.priv i k = x
  · refine ⟨⟨6+k.val,by omega⟩,?_⟩
    have hn : ¬6 + k.val < 6 := by omega
    subst x; simp [embed,hn,Fin.ext_iff]; omega
  · exact privateNeighbor T i k x (cl _ _ hc hx h)

private theorem internalPrivate : ∀ e ∈ Jogo.Gadget.internal, 6 ≤ e.1 ∨ 6 ≤ e.2 := by decide

private theorem publicIndex (T : Triples U I) (i : I) (a : Fin 9) (u : U) (s : Bool)
    (h : embed T i a = Vertex.pub u s) : a.val < 6 := by
  unfold embed at h
  split at h <;> simp_all

theorem publicNeighbor (T : Triples U I) (u v : U) (s t : Bool)
    (h : Adj T (.pub u s) (.pub v t)) : u = v ∧ t = !s := by
  rcases h with ⟨_,_,h1,h2⟩ | ⟨i,a,b,he,h⟩
  · simp_all
  · have := internalPrivate _ he
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      have := publicIndex T i a _ _ ha <;> have := publicIndex T i b _ _ hb <;> omega

/-- A nonsingleton clique without private vertices is exactly one element edge. -/
theorem outsideClique (T : Triples U I) (C : Vertex U I → Prop)
    (public : ∀ i k, ¬ C (.priv i k)) (two : ∃ x y, x ≠ y ∧ C x ∧ C y)
    (cl : ∀ x y, C x → C y → x ≠ y → Adj T x y) :
    ∃ u, ∀ x, C x ↔ x = Vertex.pub u false ∨ x = Vertex.pub u true := by
  obtain ⟨x,y,hne,hx,hy⟩ := two
  cases x with
  | priv i k => exact False.elim (public i k hx)
  | pub u s =>
    cases y with
    | priv i k => exact False.elim (public i k hy)
    | pub v t =>
      obtain ⟨rfl,rfl⟩ := publicNeighbor T u v s t (cl _ _ hx hy hne)
      refine ⟨u,?_⟩
      intro z
      cases z with
      | priv i k => simp [public]
      | pub w b =>
        constructor
        · intro hz
          by_cases eqn : Vertex.pub (I := I) u s = Vertex.pub w b
          · cases eqn; cases s <;> simp
          · obtain ⟨rfl,rfl⟩ := publicNeighbor T _ _ _ _ (cl _ _ hx hz eqn)
            cases s <;> simp
        · rintro (eqn | eqn) <;> cases eqn <;> cases s <;> simp_all
end Jogo.X3C
