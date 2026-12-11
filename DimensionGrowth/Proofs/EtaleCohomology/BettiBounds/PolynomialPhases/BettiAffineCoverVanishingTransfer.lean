/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleOddCoverCompactTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization

/-! Finite étale transfer with arbitrary coefficient sheaves on the open
and a finite map of their chosen compactifications. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- When the pulled-back compact module vanishes, the number of geometric
sheets annihilates compact cohomology downstairs, integrally. -/
theorem coverDegree_annihilatesCompact {X W B : Scheme.{0}} (V : X.Etale) [IsFinite V.hom]
    (j : X ⟶ B) [IsOpenImmersion j] (i : V.left ⟶ W) [IsOpenImmersion i] (g : W ⟶ B) [IsFinite g]
    (sq : IsPullback V.hom i j g) {R : Type} [CommRing R] (F : ModSheaf X R)
    {T : X.Etale} {I : Type} [Fintype I] (sheet : I → (T ⟶ V)) (sur : Function.Surjective T.hom)
    (enum : enumeratesCoverSheets V sheet) (q : ℕ)
    (van : Subsingleton (compactCohomology i ((arithmeticPullback V.hom (ModuleCat R)).obj F) q)) :
    Fintype.card I • 𝟙 ((fourierCompactModuleFunctor j R q).obj F) = 0 := by
  let N := (arithmeticPullback V.hom (ModuleCat R)).obj F
  let E := sliceSheafEquiv (ModuleCat R) V
  let D := coverDirectImage (ModuleCat R) V
  let c := D.mapIso (E.unitIso.app (F.over V) ≪≫ E.inverse.mapIso (arithmeticPullbackOver (ModuleCat R) V F).symm) ≪≫
    (arithmeticDirectImageOverIso (ModuleCat R) V).app N
  let e := (extensionByZero j R).mapIso c ≪≫ properDirectImageExtensionByZeroIso sq N
  let co := sheafCompose B.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ q
  let sh := (co.mapIso e).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology g (EtaleBaseChange.finite_coverLiftNeighborhoods g) (compactAbelianSheaf i N) q)
  let H := fourierCompactModuleFunctor j R q
  have z : IsZero (H.obj (D.obj (F.over V))) := @ModuleCat.isZero_of_subsingleton _ _ _ sh.injective.subsingleton
  let a := finiteCoverModuleDiagonal V F
  let b := finiteCoverModuleTrace V sheet sur enum F
  have e₁ : H.map a = 0 := z.eq_of_tgt _ _
  have split := congrArg H.map (finiteCoverModuleDiagonal_trace V sheet sur enum F)
  simpa only [H.map_comp, H.map_nsmul, H.map_id, show H.map (finiteCoverModuleDiagonal V F)=0 from e₁, zero_comp] using split.symm

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "K" => ↥(characterCoefficientField ι ψ)

/-- Uniform finite torsion in the compact modules at every precision
gives zero rank after taking the original inverse limit and rationalizing. -/
theorem orderSystemRank_zero_of_compactAnnihilator {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (T : ℕᵒᵖ ⥤ ModSheaf X (O)) (q m : ℕ) (positive : 0 < m)
    (ann : ∀ a, m • 𝟙 ((fourierCompactModuleFunctor j (O) q).obj (T.obj a))=0) :
    orderSystemRank ι ψ j q T=0 := by
  let H := T ⋙ fourierCompactModuleFunctor j (O) q
  have kill : m • 𝟙 (limit H) = 0 := by
    apply limit.hom_ext
    intro a
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ←Category.comp_id (limit.π H a),
      ←Preadditive.comp_nsmul, show m • 𝟙 (H.obj a)=0 from ann a, comp_zero]
  let E := ModuleCat.extendScalars (orderToCharacterField ι ψ)
  let W := E.obj (limit H)
  have killW : m • 𝟙 W = 0 := by
    simpa only [E.map_nsmul,E.map_id,E.map_zero] using congrArg E.map kill
  have allzero (x : W) : x=0 := by
    have h : m • x = 0 := ConcreteCategory.congr_hom killW x
    rw [←Nat.cast_smul_eq_nsmul (K)] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr positive.ne')
  have : Subsingleton W := ⟨fun x y ↦ (allzero x).trans (allzero y).symm⟩
  exact Module.finrank_zero_of_subsingleton (R:=K) (M:=W)

end DimensionGrowth.BettiPhaseGraph
