/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFactors
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Difference classes at original points of Hessian rank at least eight.
Their marked polar differentials live on the four-dimensional quotient.
When there are at least `n-6` actual directions a common rational factor provides
an invariant hyperplane section and bound the difference rank using the dimension of the vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private theorem independentImages {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A : V →ₗ[k] W) (rank : 2≤finrank k A.range) : ∃ a b : V,LinearIndependent k ![A a,A b] := by
  obtain ⟨f,ind⟩ := exists_linearIndependent_of_le_finrank rank
  obtain ⟨a,ea⟩ := (f 0).property
  obtain ⟨b,eb⟩ := (f 1).property
  refine ⟨a,b,?_⟩
  have eq : A.range.subtype ∘ f=![A a,A b] := by funext i;fin_cases i;exact ea.symm;exact eb.symm
  rw [←eq]
  exact ind.map' A.range.subtype A.range.ker_subtype

/-- The low-polar alternative in arbitrary original coordinates at a rank-eight point
of the cubic. The theorem applies to every subset of zeros and to every
rational singular subspace of codimension four. -/
theorem singularFourSpace_lowPolarFibre {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (dimS : finrank k S+4=n) (sing : (S:Set _)⊆singularCone F)
    (X : Set (Vec k n)) (zeros : ∀ x∈X,eval x F=0) (p : Vec k n) (hp : p∈X)
    (high : 8≤(hessian F p).rank) : let P:=quotientFibreSpan S X p
      n-6≤finrank k P → (∀ h∈P,(hessian F h).rank≤2) → finrank k P + effective F ≤ n+3 ∧ ∃ T,invariantSection F T P := by
  intro P big low
  have sub : P≤S := Submodule.span_le.mpr (by
    rintro _ ⟨x,⟨_,eq⟩,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
  let ev := (aeval (R:=k) p).toLinearMap.comp (Fintype.linearCombination k fun i ↦ pderiv i F)
  have point : P≤ev.ker := Submodule.span_le.mpr (by
    rintro _ ⟨x,mem,rfl⟩
    have d : x-p∈P := Submodule.subset_span ⟨x,mem,rfl⟩
    exact smallRadical_actualPolar hom (zeros x mem.1) (zeros p hp) (sing (sub d)))
  let H := (cubicHessianMap F).comp P.subtype
  let D := (hessian F p).mulVecLin.comp P.subtype
  let A := (dotProductEquiv k (Fin n)).toLinearMap.comp D
  have hv (h : P) : H h=hessian F h.val := cubicHessianMap_apply hom h.val
  have eqA (h : P) : A h=(H h).toBilin' p := by
    apply LinearMap.ext
    intro x
    change ((hessian F p)*ᵥh.val) ⬝ᵥ x=_
    rw [Matrix.toBilin'_apply',hv,cubicHessian_mul_swap hom p h.val,dotProduct_comm,
      (hessian_isSymm F h.val).dotProduct_mulVec_comm]
  have qval (h : P) (x : Vec k n) : (H h).toBilin' x x=2*eval x (polar F h.val) := by
    rw [Matrix.toBilin'_apply']
    exact (quadricHessian_spec (cubicPolar_homogeneous hom h.val)).2.2 x
  have zero (h : P) : (H h).toBilin' p p=0 := (qval h p).trans (by
    rw [show eval p (polar F h.val)=0 from point h.property,mul_zero])
  have keq : A.ker=D.ker := by simp only [A,LinearMap.ker_comp,LinearEquiv.ker,Submodule.comap_bot]
  let U := (hessian F p).mulVecLin.ker
  let em : D.ker →ₗ[k] U := (P.subtype.comp D.ker.subtype).codRestrict _ (fun h ↦ h.property)
  have lim := LinearMap.finrank_le_finrank_of_injective (f:=em) (fun x y e ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : U ↦ z.val) e)))
  have rkp := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rkp
  have rkA := A.finrank_range_add_finrank_ker
  have rA : 2≤finrank k A.range := by change finrank k D.ker≤finrank k (hessian F p).mulVecLin.ker at lim;rw [keq] at rkA;omega
  obtain ⟨a,b,ind⟩ := independentImages A rA
  have lin : LinearIndependent k ![(H a).toBilin' p,(H b).toBilin' p] := by rwa [←eqA,←eqA]
  obtain ⟨m,mp,fit⟩ := fiveSingleLineFinite_commonFactor H p (fun h ↦ (hv h).symm ▸ hessian_isSymm F h.val)
    (fun h ↦ (hv h).symm ▸ low _ h.property) zero a b lin
  have factor (h : P) (x : Vec k n) : 2*eval x (polar F h.val)=A h x*m x :=
    (qval h x).symm.trans ((fit h x).trans (by rw [eqA]))
  have rad (h : P) (s : Vec k n) (hs : s∈S) : A h s=0 := by
    have z (y) (hy : y∈S) : gradientAt F y=0 := funext (sing hy).2
    have van := cubicGradient_add hom h.val s
    rw [z _ (S.add_mem (sub h.property) hs),z _ (sub h.property),z _ hs,zero_add,add_zero] at van
    rw [eqA,Matrix.toBilin'_apply',hv,←van,dotProduct_zero]
  have an : A a≠0 := ind.ne_zero 0
  obtain ⟨y,active⟩ := (LinearMap.surjective_iff_ne_zero.mpr an) 1
  have inM : S≤m.ker := by
    intro s hs
    have sum := factor a (y+s)
    rw [singularSpace_radicalPolarShift hom S sing (sub a.property) hs, factor,map_add,map_add,rad _ _ hs,add_zero,active,one_mul,one_mul] at sum
    exact show m s=0 by linear_combination -sum
  have nmp : m≠0 := fun z ↦ (two_ne_zero : (2:k)≠0) (mp.symm.trans (DFunLike.congr_fun z p))
  have off : p∉S := fun h ↦ (two_ne_zero : (2:k)≠0) (mp.symm.trans (inM h))
  have rankK : finrank k A.ker≤finrank k (kernelSpace F) := by
    let E : A.ker →ₗ[k] kernelSpace F := (P.subtype.comp A.ker.subtype).codRestrict _ (by
      intro h
      apply Submodule.subset_span
      change polar F h.val.val=0
      apply MvPolynomial.funext
      intro x
      have vanish := factor h.val x
      rw [show A h.val=0 from h.property,LinearMap.zero_apply,zero_mul] at vanish
      simpa using vanish)
    exact LinearMap.finrank_le_finrank_of_injective (f:=E) (fun x y e ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : kernelSpace F ↦ z.val) e)))
  have vertexSize : effective F+finrank k (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
  let W := S⊔k ∙ p
  have within : A.range≤W.dualAnnihilator := by
    rintro u ⟨h,rfl⟩
    apply (W.mem_dualAnnihilator _).mpr
    intro s hs
    apply (sup_le (show S≤(A h).ker from fun x hx ↦ rad h x hx) ((Submodule.span_singleton_le_iff_mem ..).mpr (show p∈(A h).ker by
      change A h p=0;rw [eqA];exact zero h))) hs
  have cap := Submodule.finrank_mono within
  have dwa := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_fin_fun] at dwa
  have dw : finrank k W=finrank k S+1 := Submodule.finrank_sup_span_singleton off
  have wa : finrank k W+finrank k W.dualAnnihilator=n := dwa
  have annRank {s w t n : ℕ} (h : s+4=n) (j : w=s+1) (q : w+t=n) : t=3 := by omega
  have upper : finrank k A.range≤3 := cap.trans_eq (annRank dimS dw wa)
  refine ⟨by omega,m.ker,?_⟩
  have cod := (Module.Dual.finrank_ker_add_one_of_ne_zero nmp).trans (finrank_fin_fun k)
  have incl := sub.trans inM
  refine ⟨cod,incl,fun x hx h hh ↦ (sectionVertex_invariant F m.ker cod).2.2 x hx h ⟨incl hh,?_⟩⟩
  intro w hw
  have test := factor ⟨h,hh⟩ w
  rw [show m w=0 from hw,mul_zero] at test
  simpa using test

/-- For a five-output generically finite cubic, the big fibre has the
exact difference rank used by the twelve-coordinate count. -/
theorem fiveSingleLineFinite_largeFibreGeometry {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (eff : effective F=9) (S : Submodule k (Vec k n)) (dimS : finrank k S+4=n) (sing : (S:Set _)⊆singularCone F)
    (X : Set (Vec k n)) (zeros : ∀ x∈X,eval x F=0) (p : Vec k n) (hp : p∈X)
    (high : 8≤(hessian F p).rank) : let P:=quotientFibreSpan S X p
      n-6≤finrank k P → (∀ h∈P,(hessian F h).rank≤2) → finrank k P≤n-6 ∧ ∃ T,invariantSection F T P := by
  intro P big low
  obtain ⟨rank,H,inv⟩ := singularFourSpace_lowPolarFibre hom S dimS sing X zeros p hp high big low
  change finrank k P + effective F ≤ n+3 at rank
  rw [eff] at rank
  exact ⟨by omega,H,inv⟩

end DimensionGrowth
