/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopTracePairing
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverOriginal

/-! On the finite étale phase charts the left-nondegenerate pairing at
modulus two applies directly to the chosen ambient cover. No boundary
dimension estimate enters this step. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport the trace on an integral dense compactification back to the
specified ambient proper model, even if it is reducible or nonreduced. -/
theorem fourierFiniteEtaleAffineTrace_onModel {K : Type} [Field K] {d N : ℕ} {perfect : Prop}
    (trace : FourierFiniteEtaleAffineTrace K d N perfect) {W X : Scheme.{0}} [IsIntegral W] [IsAffine W]
    {g : MvPolynomial (Fin d) K} (nz : g ≠ 0) (π : W ⟶ Spec (.of (Localization.Away g))) [IsFinite π] [Etale π]
    (j : W ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (f : X ⟶ Spec (.of K)) [IsProper f]
    (over : j ≫ f = π ≫ Spec.algebraMap K (Localization.Away g)) :
    ∃ t : fourierStacksConstantCompactExt j (ZMod N) (2*d) →+ ZMod N,
      Function.Injective t ∧ (perfect → Function.Surjective t) := by
  let q := π ≫ Spec.algebraMap K (Localization.Away g)
  let h : Over.mk q ⟶ Over.mk (j.imageι ≫ f) := Over.homMk j.toImage (by
    change j.toImage ≫ j.imageι ≫ f = q
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact over)
  let M : CompactificationOf (Over.mk q) := ⟨StructuredArrow.mk h,
    inferInstanceAs (IsOpenImmersion j.toImage),inferInstanceAs (IsProper (j.imageι ≫ f))⟩
  obtain ⟨t,inj,sur⟩ := trace W g nz π M (inferInstanceAs (IsIntegral j.image)) j.toImage.denseRange
  let v := fourierStacksExtSchematicClosure j (ZMod N) (2*d)
  let h0 := fourierConstantEtaleH0Dual W N
  exact ⟨(h0.toAddMonoidHom.comp t).comp v.toAddMonoidHom,
    h0.injective.comp (inj.comp v.injective),fun eq ↦ h0.surjective.comp ((sur eq).comp v.surjective)⟩

variable {k K A B : Type} [Field k] [Fintype k] [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [IsDomain B] [Algebra k B]

/-- On the fixed model of the original phase, left-nondegeneracy of the
constant trace pairing at modulus two kills every nontrivial specialization
of the entire regular two-adic tower on the specified open. -/
theorem FourierAmbientCoverModel.topDegree_of_finiteEtaleTrace (r : A)
    (M : FourierAmbientCoverModel (k := k) (K := K) r) (φ : A →+* B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (s : B) (hs : φ r = s)
    [IsDomain (Cover k s)] [NoetherianSpace (Spec (.of (Cover k s)))]
    {d : ℕ} {g : MvPolynomial (Fin d) K} (nz : g ≠ 0)
    (π : Spec (.of (Cover k s)) ⟶ Spec (.of (Localization.Away g))) [IsFinite π] [Etale π]
    (over : Spec.algebraMap B (Cover k s) ≫ Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap K A =
      π ≫ Spec.algebraMap K (Localization.Away g))
    (odd : 2 < ringChar k) (pair : FourierFiniteEtaleAffineTrace K d 2 False)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) s (Spec.map (CommRingCat.ofHom φ) ≫ M.base.j) (2*d)))) := by
  obtain ⟨i,oi,sq⟩ := M.restrict r φ s hs
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  have fac : i ≫ M.finiteMap ≫ M.base.p = π ≫ Spec.algebraMap K (Localization.Away g) := by
    rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc,M.base.obj.ι_π]
    exact over
  obtain ⟨t,inj,_⟩ := fourierFiniteEtaleAffineTrace_onModel pair nz π i (M.finiteMap ≫ M.base.p) fac
  exact fourierPhase_specialize_of_binaryExt s _ i M.finiteMap sq (2*d) (Finite.of_injective t inj)
    ((Nat.card_le_card_of_injective t inj).trans_lt (by simpa using odd)) (ne_of_gt odd) ι ψ nt

end DimensionGrowth
