/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.CompleteIntersectionPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.AmbientJacobianLocalization
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarProjectiveGraph
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothSectionSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Reducedness in the original coordinates of the projected pair and
on a nonempty open of three-space graphs. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The whole ideal of the actual inner projection complete
intersection is radical, including at the cone vertex. -/
theorem SpanningCubicProjection.reducedPair {F : Poly k (n+1)} {S : Set (Vec k (n+1))}
    {p : Vec k (n+1)} (P : SpanningCubicProjection F S p) (width : 0<n) :
    (Ideal.span {P.quadric,P.residual}).IsRadical := by
  cases n with
  | zero => omega
  | succ m =>
    exact (polynomialPair_detectedAtMinimalPrimes _ _ P.irreducible.ne_zero P.coprime).isRadical
      (fun J hJ _ hx ↦ P.componentClearDenominator J hJ hx)

/-- Every minimal component of a pair of affine equations has codimension at most two. -/
theorem pairComponent_dimensionLower [IsAlgClosed k]
    (Q G : Poly k n) (nz : Q≠0) (P : Ideal (Poly k n)) (minimal : P∈(Ideal.span {Q,G}).minimalPrimes) :
    (n : WithBot ℕ∞) ≤ affineDim (zeroLocus k P) + 2 := by
  let _ : P.IsPrime := minimal.isPrime
  have q : Q∈P := minimal.le (Ideal.subset_span (Set.mem_insert ..))
  have g : G∈P := minimal.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have qle : Ideal.span {Q} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr q
  obtain ⟨J,minJ,jp⟩ := Ideal.exists_minimalPrimes_le qle
  let _ : J.IsPrime := minJ.isPrime
  have first : J ∈ ((⊥ : Ideal (Poly k n)) ⊔ Ideal.span {Q}).minimalPrimes := by
    rw [bot_sup_eq]
    exact minJ
  have ambient : ringKrullDim (Poly k n) = ↑n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  have one := (section_minimalPrime_dimension (⊥ : Ideal (Poly k n)) (F:=Q) nz J first).trans
    ((ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Poly k n))).trans ambient)
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  by_cases member : G∈J
  · have eq : J=P := jp.antisymm (minimal.2 ⟨inferInstance,by
        rw [Ideal.span_insert]
        exact sup_le minJ.le ((Ideal.span_singleton_le_iff_mem _).mpr member)⟩ jp)
    rw [←eq,←one]
    exact add_le_add_right (by decide : (1 : WithBot ℕ∞) ≤ 2) _
  · have min : P ∈ (J ⊔ Ideal.span {G}).minimalPrimes := by
      refine ⟨⟨inferInstance,sup_le jp ((Ideal.span_singleton_le_iff_mem _).mpr g)⟩,?_⟩
      intro B hB bp
      have le : Ideal.span {Q,G} ≤ J ⊔ Ideal.span {G} := by
        rw [Ideal.span_insert]
        exact sup_le_sup_right minJ.le _
      exact minimal.2 ⟨hB.1,le.trans hB.2⟩ bp
    have two := section_minimalPrime_dimension J member P min
    rw [←one,←two]
    simp only [add_assoc,one_add_one_eq_two,le_refl]

/-- A common irreducible divisor would give a hypersurface in the common zero locus. -/
theorem pair_isRelPrime_of_codimension [IsAlgClosed k] {Q G : Poly k n} (nz : Q≠0)
    (dim : affineDim {x | eval x Q=0 ∧ eval x G=0} + 1 < n) : IsRelPrime Q G := by
  intro a aq ag
  by_contra nonunit
  obtain ⟨t,irr,ta⟩ := WfDvdMonoid.exists_irreducible_factor nonunit
    (fun zero ↦ nz (zero_dvd_iff.mp (zero ▸ aq)))
  let T : Ideal (Poly k n) := Ideal.span {t}
  let _ : T.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have sub : zeroLocus k T ⊆ {x | eval x Q=0 ∧ eval x G=0} := by
    intro x hx
    exact ⟨hx _ (Ideal.mem_span_singleton.mpr (ta.trans aq)),hx _ (Ideal.mem_span_singleton.mpr (ta.trans ag))⟩
  have upper := affineDim_mono sub
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus] at upper
  have one := affineHypersurface_dimension t irr.ne_zero irr.not_isUnit
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at one
  exact dim.not_ge (one.symm.le.trans (add_le_add_left upper 1))

/-- In four affine coordinates a quadratic-cubic pair with at most
finitely many projective rank-defect directions is a proper reduced
complete intersection. The tangent quadric may be reducible. -/
theorem spacePair_reduced_of_isolated [IsAlgClosed k] {Q G : Poly k 4} (q : Q.IsHomogeneous 2)
    (g : G.IsHomogeneous 3) (sing : dimAtMost (singularCI ![Q,G]) 1) :
    Q≠0 ∧ IsRelPrime Q G ∧ (Ideal.span {Q,G}).IsRadical := by
  have q0 : eval 0 Q=0 := by rw [eval_zero]; exact q.coeff_eq_zero (by simp)
  have g0 : eval 0 G=0 := by rw [eval_zero]; exact g.coeff_eq_zero (by simp)
  have expected := equationSystemDimension_of_singular (by decide : 2≤4) ![Q,G]
    (by simpa [Fin.forall_fin_succ] using And.intro q0 g0)
    (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost sing).trans (by norm_num)))
  have dim : affineDim {x | eval x Q=0 ∧ eval x G=0}=2 := by simpa [Fin.forall_fin_succ] using expected
  have nz := (pairSection_expectedDimension (by decide : 2≤4) q0 g0 (dimAtMost_of_affineDim_le _ dim.le)).1
  have cop := pair_isRelPrime_of_codimension nz (by rw [dim]; norm_num)
  refine ⟨nz,cop,(polynomialPair_detectedAtMinimalPrimes Q G nz cop).isRadical ?_⟩
  intro P minP x hx
  have lower := pairComponent_dimensionLower Q G nz P minP
  obtain ⟨z,on,off⟩ : ∃ z∈zeroLocus k P, z∉singularCI ![Q,G] := by
    by_contra! all
    have upper := (affineDim_mono all).trans (affineDim_le_of_dimAtMost sing)
    have impossible := lower.trans (add_le_add_left upper 2)
    norm_num at impossible
  have nonzero : ∃ i j, pderiv i Q*pderiv j G-pderiv j Q*pderiv i G ∉ P := by
    by_contra! all
    apply off ((innerProjection_pairCriterion Q G z).mpr ⟨on _ (minP.le (Ideal.subset_span (Set.mem_insert ..))),
      on _ (minP.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),fun i j ↦ ?_⟩)
    exact sub_eq_zero.mp (by simpa only [aeval_eq_eval,map_sub,map_mul,gradientAt] using on _ (all i j))
  obtain ⟨i,j,minor⟩ := nonzero
  exact jacobianPair_clearDenominator P minP minor hx

/-- In every coordinate chart of the Grassmannian a nonempty
principal open consists of proper reduced three-space sections of the
actual projected pair. Only finitely many projective directions on
such a section have deficient Jacobian rank. -/
theorem SpanningCubicProjection.reducedThreeSpaceOpen [IsAlgClosed k] [CharZero k]
    {s : ℕ} {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}
    (P : SpanningCubicProjection F S p) (dim : affineDim S=↑(n-3))
    (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n) :
    ∃ A : Poly k (4*(s+1)), A≠0 ∧ ∀ W, eval W A≠0 →
      let L := chartSectionMap e W
      let Q := linearPullback L P.quadric
      let G := linearPullback L P.residual
      Q≠0 ∧ IsRelPrime Q G ∧ (Ideal.span {Q,G}).IsRadical ∧ dimAtMost (singularCI ![Q,G]) 1 := by
  have size : 4+(s+1)=n := by simpa using Fintype.card_congr e
  cases n with
  | zero => omega
  | succ n =>
    have upstairs : dimAtMost (singularCone (innerProjectionForm P.quadric P.residual)) ((n+1)-3 : ℕ) := by
      apply dimAtMost_of_affineDim_le
      rw [←P.component.2.2.2,←dim]
      exact linearImage_dimension_le S _ P.frame.toLinearMap P.frame.symm.toLinearMap
        (fun _ h ↦ h) (fun x _ ↦ P.frame.symm_apply_apply x)
    have sing := innerProjection_singularDimension P.quadric_hom P.rank upstairs
    have g0 : P.residual≠0 := fun zero ↦ P.irreducible.isRelPrime_iff_not_dvd.mp P.coprime (zero ▸ dvd_zero _)
    let D := {x | eval x P.quadric=0 ∧ eval x P.residual=0}
    have cap : dimAtMost D ((n+1)-2 : ℕ) := by
      rcases Set.eq_empty_or_nonempty D with empty | some
      · exact Or.inl empty
      obtain ⟨d,degree,fit⟩ := properIntersection_dimension P.quadric P.residual P.irreducible
        (P.irreducible.isRelPrime_iff_not_dvd.mp P.coprime) D some (fun _ h ↦ h.1) (fun _ h ↦ h.2)
      exact dimAtMost_of_affineDim_le _ (degree.le.trans (by exact_mod_cast (show d≤n+1-2 by omega)))
    obtain ⟨_,test⟩ := fourPolar_projectiveGraphTest 3 s n 1
    obtain ⟨A,nonzero,_,good⟩ := test k P.quadric P.residual e P.quadric_hom P.residual_hom g0 cap
      ((show (n+1)-3=s+1+1 by omega) ▸ sing)
    refine ⟨A,nonzero,fun W h ↦ ?_⟩
    have isolated := good W h
    obtain ⟨nz,rel,red⟩ := spacePair_reduced_of_isolated
      (homogeneous_linearPullback _ P.quadric_hom) (homogeneous_linearPullback _ P.residual_hom) isolated
    exact ⟨nz,rel,red,isolated⟩

end DimensionGrowth
