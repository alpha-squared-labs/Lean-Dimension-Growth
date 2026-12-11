/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFivePolarTest
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! A common kernel direction in the binary normal plane forces the
restricted first polars from S to have dimension at most one. This
gives the rank-five polar test directly in terms of the actual vertex
of the hyperplane section. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n R : ℕ}

omit [CharZero k] in
/-- A common kernel direction in the binary plane determines one
linear form f, normalized on an actual complement p in H. Every
first polar from the original span restricts to a multiple of f². -/
theorem normalFlag_binaryKernel_squareOutputs_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) {v : Vec k n} (vh : v ∈ H) (voff : v ∉ S)
    (miss : ∀ w ∈ H, ∀ s ∈ S, w ⬝ᵥ hessian F s *ᵥ v=0) :
    ∃ p ∈ H, ∃ f : Vec k n →ₗ[k] k, f p=1 ∧ H ⊓ f.ker=S ⊔ k ∙ v ∧
      ∀ s ∈ S, ∀ z ∈ H, eval z (polar F s)=(f z)^2*eval p (polar F s) := by
  classical
  obtain ⟨_,sub,_,y,Q,_,sym,hyper,grad,_,_⟩ := flag
  let U := S ⊔ k ∙ v
  have inside : U ≤ H := sup_le sub ((Submodule.span_singleton_le_iff_mem ..).mpr vh)
  have dimU : finrank k U=finrank k S+1 := Submodule.finrank_sup_span_singleton voff
  obtain ⟨p,ph,out⟩ := Set.not_subset.mp (show ¬(H:Set (Vec k n)) ⊆ U from fun le ↦
    (by have := Submodule.finrank_mono (show H≤U from le); omega))
  have span : U ⊔ k ∙ p=H := Submodule.eq_of_le_of_finrank_eq
    (sup_le inside ((Submodule.span_singleton_le_iff_mem ..).mpr ph))
    ((Submodule.finrank_sup_span_singleton out).trans (by omega))
  have kill (s : S) (z : Vec k n) (zh : z ∈ H) (u : Vec k n) (hu : u ∈ U) :
      z ⬝ᵥ hessian F s.val *ᵥ u=0 := by
    obtain ⟨x,xs,t,ht,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have zy : z ⬝ᵥ y=0 := (dotProduct_comm ..).trans ((Set.ext_iff.mp hyper z).mp zh)
    rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,normalGradient_hessianPair hom sym grad s.property xs,
      dotProduct_smul,zy,miss z zh s.val s.property,smul_zero,smul_zero,zero_add]
  obtain ⟨f,fU,fp⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[k] k) out (1:k)
  have kerU : U ≤ f.ker := by
    intro x hx
    change f x=0
    exact DFunLike.congr_fun fU (⟨x,hx⟩ : U)
  have coefficient (x : Vec k n) (xu : x ∈ U) (b : k) : f (x+b • p)=b := by
    rw [map_add,map_smul,show f x=0 from kerU xu,fp,smul_eq_mul,mul_one,zero_add]
  have trace : H ⊓ f.ker=U := le_antisymm (by
    rintro z ⟨hz,zero⟩
    obtain ⟨x,xu,w,hw,rfl⟩ := Submodule.mem_sup.mp (show z ∈ U ⊔ k ∙ p from span ▸ hz)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have nz : b=0 := (coefficient x xu b).symm.trans zero
    simpa only [nz,zero_smul,add_zero] using xu) (le_inf inside kerU)
  have diag (s : S) (z : Vec k n) : z ⬝ᵥ hessian F s.val *ᵥ z=2*eval z (polar F s.val) := by
    rw [← cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 z
  refine ⟨p,ph,f,fp,trace,?_⟩
  intro s hs z hz
  let s' : S := ⟨s,hs⟩
  obtain ⟨x,xu,w,hw,rfl⟩ := Submodule.mem_sup.mp (show z ∈ U ⊔ k ∙ p from span ▸ hz)
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have px := kill s' p ph x xu
  have xp : x ⬝ᵥ hessian F s'.val *ᵥ p=0 := (hessian_isSymm F s'.val).dotProduct_mulVec_comm.trans px
  have d := diag s' (x+b • p)
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_add,dotProduct_smul,
    dotProduct_smul,kill s' x (inside xu) x xu,xp,px,diag s' p] at d
  rw [coefficient x xu b]
  change eval (x+b • p) (polar F s'.val)=b^2*eval p (polar F s'.val)
  simp only [smul_eq_mul] at d
  apply (mul_right_inj' (NeZero.ne (2:k))).mp
  linear_combination -d

theorem normalFlag_binaryKernel_squareOutputs {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) {v : Vec k n} (vh : v ∈ H) (voff : v ∉ S)
    (miss : ∀ w ∈ H, ∀ s ∈ S, w ⬝ᵥ hessian F s *ᵥ v=0) :
    ∃ p ∈ H, ∃ f : Vec k n →ₗ[k] k, f p=1 ∧ H ⊓ f.ker=S ⊔ k ∙ v ∧
      ∀ s ∈ S, ∀ z ∈ H, eval z (polar F s)=(f z)^2*eval p (polar F s) :=
  normalFlag_binaryKernel_squareOutputs_of_odd hom flag width vh voff miss

omit [CharZero k] in
/-- The kernel of a single functional on S is contained in the
vertex of the actual cubic section on H if all its outputs share a
kernel direction. -/
theorem normalFlag_binaryKernel_vertexCodim_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) {v : Vec k n} (vh : v ∈ H) (voff : v ∉ S)
    (miss : ∀ w ∈ H, ∀ s ∈ S, w ⬝ᵥ hessian F s *ᵥ v=0) :
    finrank k S ≤ finrank k (S ⊓ sectionVertexSpace F H : Submodule k (Vec k n))+1 := by
  obtain ⟨p,_,f,_,_,formula⟩ := normalFlag_binaryKernel_squareOutputs_of_odd hom flag width vh voff miss
  let g := (dotProductEquiv k _ (gradientAt F p)).comp S.subtype
  have ker : g.ker.map S.subtype ≤ S ⊓ sectionVertexSpace F H := by
    rintro _ ⟨s,gs,rfl⟩
    have zp : eval p (polar F s.val)=0 := (eval_polar_eq_dot_gradient ..).trans
      ((dotProduct_comm ..).trans (show g s=0 from gs))
    exact ⟨s.property,flag.2.1 s.property,fun x hx ↦ (formula s.val s.property x hx).trans (by rw [zp,mul_zero])⟩
  have lower := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at lower
  have total := g.finrank_range_add_finrank_ker
  have atMost := g.range.finrank_le.trans_eq (finrank_self k)
  omega

theorem normalFlag_binaryKernel_vertexCodim {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) {v : Vec k n} (vh : v ∈ H) (voff : v ∉ S)
    (miss : ∀ w ∈ H, ∀ s ∈ S, w ⬝ᵥ hessian F s *ᵥ v=0) :
    finrank k S ≤ finrank k (S ⊓ sectionVertexSpace F H : Submodule k (Vec k n))+1 :=
  normalFlag_binaryKernel_vertexCodim_of_odd hom flag width vh voff miss

/-- At rank five failure of the test exhibits the single square
normal form directly, including the case where all outputs vanish.
The complementary vector, square covector and polar coefficients
are all taken in the original flag. -/
theorem normalFlag_rankFive_polarOrSquare {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (rank : 5 ≤ R) (width : finrank k S+2=finrank k H) :
    polarTest F A S H ∨ ∃ v ∈ H, v ∉ S ∧ ∃ p ∈ H, ∃ f : Vec k n →ₗ[k] k,
      f p=1 ∧ H ⊓ f.ker=S ⊔ k ∙ v ∧ ∀ s ∈ S, ∀ z ∈ H, eval z (polar F s)=(f z)^2*eval p (polar F s) := by
  by_cases active : ∀ v ∈ H, v ∉ S → ∃ w ∈ H, ∃ s ∈ S, w ⬝ᵥ hessian F s *ᵥ v≠0
  · exact Or.inl (normalFlag_polarTest_of_activeCovectors hom flag rank active)
  push Not at active
  obtain ⟨v,vh,voff,miss⟩ := active
  exact Or.inr ⟨v,vh,voff,normalFlag_binaryKernel_squareOutputs hom flag width vh voff miss⟩

/-- Two independent outputs mean precisely that the space of
tangential first polars modulo the section vertex has dimension at
least two. At transverse rank at least five the original polar test
holds on every direction of the binary normal plane. -/
theorem normalFlag_polarTest_of_twoBinaryOutputs {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 5 ≤ R)
    (width : finrank k S+2=finrank k H)
    (outputs : finrank k (S ⊓ sectionVertexSpace F H : Submodule k (Vec k n))+2 ≤ finrank k S) :
    polarTest F A S H := by
  apply normalFlag_polarTest_of_activeCovectors hom flag rank
  intro v vh voff
  by_contra! miss
  have bound := normalFlag_binaryKernel_vertexCodim hom flag width vh voff miss
  omega

end DimensionGrowth
