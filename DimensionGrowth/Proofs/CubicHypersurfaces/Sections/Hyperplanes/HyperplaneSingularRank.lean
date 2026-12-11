/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularCylinder
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanGradient
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! Effective rank in the hyperplane-span case of the cubic sevenfold classification and the count
when a maximal singular component spans a hyperplane. For a vertex direction of the restricted
cubic the ambient Hessian annihilates the entire hyperplane. Its quadratic polar is therefore
determined by a single value transverse to that hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

omit [CharZero k] in
/-- A symmetric form that kills a hyperplane is determined by its value
at one point off the hyperplane. -/
theorem hyperplaneRadical_quadratic {H : Submodule k (Vec k n)} (width : finrank k H+1=n)
    {p : Vec k n} (off : p∉H) {M : Mat k n} (sym : M.IsSymm) (kill : H≤M.mulVecLin.ker)
    (atP : p ⬝ᵥ M *ᵥ p=0) (x : Vec k n) : x ⬝ᵥ M *ᵥ x=0 := by
  have all : H ⊔ k ∙ p=⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton off,finrank_fin_fun,width])
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x∈H ⊔ k ∙ p from all ▸ Submodule.mem_top)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have uz : M *ᵥ u=0 := kill hu
  have up : u ⬝ᵥ M *ᵥ p=0 := sym.dotProduct_mulVec_comm.trans (by rw [uz,dotProduct_zero])
  rw [mulVec_add,mulVec_smul,uz,zero_add,dotProduct_smul,add_dotProduct,up,zero_add,smul_dotProduct,
    atP,smul_zero,smul_zero]

/-- All section vertex directions are obtained by mapping the kernel
of the partial derivatives of the restricted polynomial. -/
theorem sectionVertex_polarKernel (F : Poly k n) (L : Vec k m →ₗ[k] Vec k n) :
    (Fintype.linearCombination k fun i ↦ pderiv i (linearPullback L F)).ker.map L=
      sectionVertexSpace F L.range := by
    ext x
    constructor
    · rintro ⟨v,van,rfl⟩
      refine ⟨LinearMap.mem_range_self _ _,?_⟩
      rintro _ ⟨u,rfl⟩
      have zero : polar (linearPullback L F) v=0 := van
      rw [←eval_linearPullback,←polar_linearPullback,zero,map_zero]
    · rintro ⟨⟨v,rfl⟩,van⟩
      refine ⟨v,?_,rfl⟩
      change polar (linearPullback L F) v=0
      apply MvPolynomial.funext
      intro u
      rw [polar_linearPullback,eval_linearPullback,van _ (LinearMap.mem_range_self L u),map_zero]

/-- The effective rank on a linear section is the codimension of its
vertex in that section, in the original ambient coordinates. -/
theorem sectionVertex_effective_rank (F : Poly k n) (L : Vec k m →ₗ[k] Vec k n)
    (inj : Function.Injective L) :
    effective (linearPullback L F)+finrank k (sectionVertexSpace F L.range)=m := by
  rw [←sectionVertex_polarKernel,←(Submodule.equivMapOfInjective L inj _).finrank_eq]
  exact (vertex_kernel_rank (linearPullback L F)).2

/-- Suppose that the vertex of the restriction preserves a spanning
singular set in the hyperplane. The ambient cubic gains at most two
effective variables. Equality forces its entire singular cone into
that hyperplane. -/
theorem hyperplaneSingular_effectiveExtension {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L) (width : m+1=n)
    (S : Set (Vec k n)) (span : L.range=Submodule.span k S) (sing : S⊆singularCone F) (origin : 0∈S)
    (stable : ∀ a∈vertex (linearPullback L F), ∀ x∈S, x+L a∈S) :
    effective F≤effective (linearPullback L F)+2 ∧
      (effective (linearPullback L F)+1<effective F → singularCone F⊆L.range) := by
  let H := L.range
  let G := linearPullback L F
  let A := (Fintype.linearCombination k fun i ↦ pderiv i G).ker
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have wh : finrank k H+1=n := by rw [show H=L.range from rfl,LinearMap.finrank_range_of_inj inj,finrank_fin_fun,width]
  have proper : ∃ p : Vec k n, p∉H := by
    by_contra! all
    have full : H=⊤ := (Submodule.eq_top_iff'.mpr all)
    rw [full,finrank_top,finrank_fin_fun] at wh
    omega
  obtain ⟨p,off,hit⟩ : ∃ p : Vec k n, p∉H ∧ (¬singularCone F⊆H → p∈singularCone F) := by
    by_cases inside : singularCone F⊆H
    · obtain ⟨p,out⟩ := proper
      exact ⟨p,out,fun fail ↦ (fail inside).elim⟩
    obtain ⟨p,s,out⟩ := Set.not_subset.mp inside
    exact ⟨p,out,fun _ ↦ s⟩
  have rad (a : A) : H≤(hessian F (L a.val)).mulVecLin.ker := by
    rw [show H=Submodule.span k S from span]
    apply Submodule.span_le.mpr
    intro x hx
    have va : a.val∈vertex G := a.property
    have amem : L a.val∈S := by simpa using stable a.val va 0 origin
    have grad (u : Vec k n) (hu : u∈S) : gradientAt F u=0 := funext (sing hu).2
    have sum := cubicGradient_add hom x (L a.val)
    rw [grad _ (stable a.val va x hx),grad _ hx,grad _ amem,zero_add,add_zero,
      cubicHessian_mul_swap hom] at sum
    exact sum.symm
  let g := ((aeval p).toLinearMap.comp D).comp (L.comp A.subtype)
  have sub : (g.ker.map (L.comp A.subtype))≤D.ker := by
    rintro _ ⟨a,zero,rfl⟩
    change polar F (L a.val)=0
    have qp : eval p (polar F (L a.val))=0 := zero
    have diag (x : Vec k n) : x ⬝ᵥ hessian F (L a.val) *ᵥ x = 2*eval x (polar F (L a.val)) := by
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 x
    apply MvPolynomial.funext
    intro x
    have hu := hyperplaneRadical_quadratic wh off (hessian_isSymm F _) (rad a)
      ((diag p).trans (by rw [qp,mul_zero])) x
    rw [diag x] at hu
    exact ((mul_eq_zero.mp hu).resolve_left (by norm_num)).trans (map_zero _).symm
  have small : finrank k g.ker ≤ finrank k D.ker :=
    (Submodule.equivMapOfInjective (L.comp A.subtype) (inj.comp A.subtype_injective) g.ker).finrank_eq.le.trans
      (Submodule.finrank_mono sub)
  have row := g.range.finrank_le.trans_eq (finrank_self k)
  have total : finrank k g.range + finrank k g.ker = finrank k A := g.finrank_range_add_finrank_ker
  have src : effective G+finrank k A=m := (vertex_kernel_rank G).2
  have dst : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
  constructor
  · change effective F≤effective G+2
    lia
  · change effective G+1<effective F → singularCone F⊆H
    intro gain
    by_contra missing
    have grad : gradientAt F p=0 := funext (hit missing).2
    have gz : g=0 := by
      ext1 a
      change eval p (polar F (L a.val))=0
      rw [eval_polar_eq_dot_gradient,grad]
      exact dotProduct_zero _
    have trivialRange : finrank k g.range=0 := by rw [gz,LinearMap.range_zero,finrank_bot]
    lia

/-- For each spanning component the effective rank is at most eight.
At rank eight the component and the entire singular cone span the same
hyperplane, independently of the chosen component. -/
theorem hyperplaneSpan_componentGeometry (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {F : Poly K n} (geo : geoForm 3 F)
    (codim : singularCodim F 3) {Z : Set (Vec (Alg K) n)} (comp : maxSingularComponent (geometric F) Z)
    (hw : finrank (Alg K) (Submodule.span (Alg K) Z)+1=n) :
    (∀ a∈sectionVertexSpace (geometric F) (Submodule.span (Alg K) Z), ∀ x∈Z, x+a∈Z) ∧
    effective F≤8 ∧ (8≤effective F →
      Submodule.span (Alg K) (singularCone (geometric F))=Submodule.span (Alg K) Z ∧
      finrank (Alg K) (sectionVertexSpace (geometric F) (Submodule.span (Alg K) Z))+7=n) := by
  obtain ⟨d,dim,ambient⟩ := codim
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  let H := Submodule.span (Alg K) Z
  have dh : finrank (Alg K) H=m := by change finrank (Alg K) H+1=m+1 at hw;omega
  obtain ⟨L,J,inv,imageH,imageZ,sp,dimS⟩ := spanCoordinates Z
  let S := L ⁻¹' Z
  let G := linearPullback L (geometric F)
  have hom := geo.1.map (algebraMap K (Alg K))
  have hG := homogeneous_linearPullback L hom
  obtain ⟨p,hp,value⟩ := irreducibleCubic_properHyperplane (geometric F) hom geo.2 H dh
  obtain ⟨t,rfl⟩ := (show p∈L.range from imageH.symm ▸ hp)
  have nz : G≠0 := by
    intro eq
    apply value
    rw [←eval_linearPullback]
    change eval t G=0
    rw [eq,map_zero]
  have cone := closedCone_preimage L comp.1
  have prime := prime_linear_preimage comp.2.1 inv imageZ
  have sg : S⊆singularCone G := by
    intro x hx
    obtain ⟨z,gz⟩ := comp.2.2.1 hx
    apply (singular_linearPullback_iff L _ x).mpr
    exact ⟨z,fun v _ ↦ by simp [gradientAt,dot,gz]⟩
  have ds : affineDim S=d := dimS.trans (comp.2.2.2.trans dim)
  have size : d+3=finrank (Alg K) H := by omega
  have cap := (singularSpanning_dimension hilbert hG nz cone prime sp sg ds).2 size
  change effective G ≤ 6 at cap
  have stable := singularSpanning_vertexTranslations hilbert hG nz cone prime sp sg ds size
  have ne : Z.Nonempty := Set.ne_empty_iff_nonempty.mp fun e ↦ comp.2.1.ne_top (e ▸ vanishingIdeal_empty)
  obtain ⟨z,hz⟩ := ne
  have origin : (0 : Vec (Alg K) (m+1))∈Z := by simpa using comp.1.2 0 z hz
  have translations : ∀ v∈vertex G, ∀ x∈Z, x+L v∈Z := by
      intro v hv x hx
      obtain ⟨u,hu,rfl⟩ := imageZ.symm ▸ hx
      rw [←map_add]
      exact stable v hv u hu
  constructor
  · rw [←imageH,←sectionVertex_polarKernel]
    rintro _ ⟨v,hv,rfl⟩
    exact translations v hv
  obtain ⟨extension,contains⟩ := hyperplaneSingular_effectiveExtension hom L (Function.LeftInverse.injective inv)
    (show finrank (Alg K) H+1=m+1 from hw) Z imageH comp.2.2.1 origin translations
  rw [effective_baseChange] at extension contains
  change effective F≤effective G+2 at extension
  refine ⟨by omega,fun eight ↦ ⟨le_antisymm ?_ (Submodule.span_mono comp.2.2.1),?_⟩⟩
  · rw [←imageH]
    apply Submodule.span_le.mpr
    apply contains
    change effective G+1<effective F
    omega
  · have rank := sectionVertex_effective_rank (geometric F) L (Function.LeftInverse.injective inv)
    change effective G+finrank (Alg K) (sectionVertexSpace (geometric F) L.range)=finrank (Alg K) H at rank
    rw [imageH] at rank
    omega

theorem hyperplaneSpan_effective_le_eight (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {F : Poly K n} (geo : geoForm 3 F)
    (codim : singularCodim F 3) (hyper : spanCase F 1) : effective F≤8 := by
  obtain ⟨Z,comp,hw⟩ := hyper
  exact (hyperplaneSpan_componentGeometry hilbert geo codim comp hw).2.1

end DimensionGrowth
