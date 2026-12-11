/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualTraceWitness

/-! An actual short displacement detects the one remaining polar on
a factor hyperplane. Its residual Hessian gives a common boundary for
all translations by the short subspace. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Restrict a two-dimensional pencil to a subspace on which one
nonzero member vanishes. Every surviving member is a scalar multiple
of any one whose value is nonzero somewhere on that subspace. -/
theorem polarPencil_proportionalOn {k : Type} [Field k] {n : ℕ}
    (F : Poly k n) (A W : Submodule k (Vec k n)) (two : directionalRank F A=2)
    {h u : Vec k n} (hh : h ∈ A) (nonvertex : h ∉ vertex F)
    (van : ∀ x ∈ W, eval x (polar F h)=0) (hu : u ∈ A)
    (active : ∃ x ∈ W, eval x (polar F u)≠0) :
    ∀ v ∈ A, ∃ t : k, ∀ x ∈ W, eval x (polar F v)=t*eval x (polar F u) := by
  let E := Submodule.span k ((polar F) '' (A:Set _))
  have dim : finrank k E=2 := two
  let : FiniteDimensional k E := .of_finrank_pos (dim ▸ (by decide : 0 < 2))
  have member {v : Vec k n} (hv : v ∈ A) : polar F v ∈ E :=
    Submodule.subset_span ⟨v,hv,rfl⟩
  let p : E := ⟨polar F h,member hh⟩
  let q : E := ⟨polar F u,member hu⟩
  have nz : p ≠ 0 := fun z ↦ nonvertex (congrArg Subtype.val z)
  obtain ⟨z,zw,nonzero⟩ := active
  have ind : LinearIndependent k ![p,q] := (LinearIndependent.pair_iff' nz).mpr (by
    intro t eq
    have eq' : t • polar F h=polar F u := congrArg Subtype.val eq
    apply nonzero
    rw [← eq',smul_eq_C_mul,map_mul,eval_C,van z zw,mul_zero])
  have span : Submodule.span k (Set.range ![p,q])=⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card ind).trans ((Fintype.card_fin 2).trans dim.symm))
  rw [show Set.range ![p,q]=({p,q}:Set E) from by ext; simp [or_comm]] at span
  intro v hv
  let r : E := ⟨polar F v,member hv⟩
  obtain ⟨b,t,eq⟩ := Submodule.mem_span_pair.mp (show r ∈ Submodule.span k ({p,q}:Set E) from span ▸ trivial)
  have eq' : b • polar F h+t • polar F u=polar F v := congrArg Subtype.val eq
  exact ⟨t,fun x hx ↦ by rw [← eq',smul_eq_C_mul,smul_eq_C_mul,map_add,map_mul,map_mul,eval_C,eval_C,
    van x hx,mul_zero,zero_add]⟩

/-- The integral generators defining the short span already detect
every nonvanishing restricted polar from that span. -/
theorem shortPolar_activeGenerator {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (A W : Submodule K (Vec K n)) (T : ℝ) :
    (∀ u ∈ integralBoxSpan A T, ∀ x ∈ W, eval x (polar F u)=0) ∨
      ∃ u ∈ A, u ∈ integralBox K n T ∧ ∃ x ∈ W, eval x (polar F u)≠0 := by
  classical
  by_cases existsActive : ∃ u ∈ A, u ∈ integralBox K n T ∧ ∃ x ∈ W, eval x (polar F u)≠0
  · exact Or.inr existsActive
  left
  intro u hu x hx
  let L := dotProductEquiv K _ (gradientAt F x)
  have sub : integralBoxSpan A T ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨ha,short⟩
    have eq : eval x (polar F v)=0 := by
      by_contra nz
      exact existsActive ⟨v,ha,short,x,hx,nz⟩
    rw [eval_polar_eq_dot_gradient] at eq
    exact (dotProduct_comm ..).trans eq
  rw [eval_polar_eq_dot_gradient]
  exact (dotProduct_comm ..).trans (sub hu)

/-- In the vanishing-trace case the common residual normal annihilates
all singular trace directions. Its kernel therefore contains the
entire short space. On this kernel every residual translation fixes
the residual quadratic. -/
theorem residualPencil_commonBoundary {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (A W : Submodule k (Vec k n))
    (a s : Vec k n) (sw : s ∈ W) (off : a ⬝ᵥ s ≠ 0) (root : eval s F=0)
    (van : ∀ x ∈ W, a ⬝ᵥ x=0 → eval x F=0) (inside : A ≤ W)
    (ann : ∀ u ∈ A, a ⬝ᵥ u=0) (sing : (A:Set _) ⊆ singularCone F)
    (two : directionalRank F A=2) {h u : Vec k n} (hh : h ∈ A) (nonvertex : h ∉ vertex F)
    (lost : ∀ x ∈ W, eval x (polar F h)=0) (hu : u ∈ A) (active : ∃ x ∈ W, eval x (polar F u)≠0) :
    let Q := traceResidualQuadric F a s
    let N := (quadricHessian k n Q)*ᵥ u
    (∃ x ∈ W, N ⬝ᵥ x≠0) ∧ (∀ v ∈ A, N ⬝ᵥ v=0) ∧
      ∀ x ∈ W, N ⬝ᵥ x=0 → ∀ v ∈ A, eval (x+v) Q=eval x Q := by
  intro Q N
  let M := quadricHessian k n Q
  have homQ := traceResidualQuadric_homogeneous hom a s
  have equation (v : Vec k n) (hv : v ∈ A) (x : Vec k n) (hx : x ∈ W) :
      (a ⬝ᵥ s)^2*eval x (polar F v)=(a ⬝ᵥ x)*((M*ᵥ v) ⬝ᵥ x) :=
    residual_polarNormal hom W a s sw off root van (inside hv) (ann v hv) (sing hv) x hx
  have zero (v : Vec k n) (hv : v ∈ A) : eval v Q=0 := by
    have g : gradientAt F v=0 := funext (sing hv).2
    simp [Q,traceResidualQuadric_value,ann v hv,eval_polar_eq_dot_gradient,g,dot]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,zw,nz⟩ := active
    refine ⟨z,zw,fun eq ↦ ?_⟩
    have id := equation u hu z zw
    change _ = _*(N ⬝ᵥ z) at id
    rw [eq,mul_zero] at id
    exact (mul_ne_zero (pow_ne_zero _ off) nz) id
  · intro v hv
    have id := quadric_normalIncrement homQ v u
    change eval (v+u) Q=eval v Q+N ⬝ᵥ v+eval u Q at id
    simpa [zero _ (A.add_mem hv hu),zero _ hv,zero _ hu] using id.symm
  · intro x xw nx v hv
    obtain ⟨t,scale⟩ := polarPencil_proportionalOn F A W two hh nonvertex lost hu active v hv
    let b := M*ᵥ v-t • N
    have kill := cancelTraceNormal W a b s sw off (by
      intro z zw
      have p := equation v hv z zw
      have q := equation u hu z zw
      change _ = _*(N ⬝ᵥ z) at q
      rw [scale z zw] at p
      change (a ⬝ᵥ z)*((M*ᵥ v-t • N) ⬝ᵥ z)=0
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
      linear_combination t*q-p)
    have normal := kill x xw
    change (M*ᵥ v-t • N) ⬝ᵥ x=0 at normal
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,nx,mul_zero,sub_zero] at normal
    have id := quadric_normalIncrement homQ x v
    change eval (x+v) Q=eval x Q+(M*ᵥ v) ⬝ᵥ x+eval v Q at id
    simpa only [normal,zero v hv,add_zero] using id

end DimensionGrowth
