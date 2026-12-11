/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame

/-! Scalar forms on an integral permutation cover with a split coefficient
module in the source of its internal Hom. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "M" => ModuleCat.of R R
local notation "L" => (constantSheaf (J) (ModuleCat.{0} R)).obj M

/-- Evaluation at the section one identifies internal Hom from the
constant free module of rank one with the target sheaf. -/
def regularSourceHomIso (G : ModSheaf S R) : linearHomSheaf L G ≅ G := by
  let η := toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj M)
  let v (U : S.Etale) := η.app (op U) (1 : R)
  let ev : linearHomSheaf L G ⟶ G := ⟨{
    app := fun U ↦ ModuleCat.ofHom (evaluateLocal L G U.unop (v U.unop))
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let a := sectionsEquiv L G U.unop x
      let i : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop) := Over.homMk f.unop
      have w := a.hom.naturality_apply i.op (v U.unop)
      change ((sectionsEquiv L G V.unop ((sectionsEquiv L G V.unop).symm
        (restrictLinear L G f.unop a))).hom.app (op (Over.mk (𝟙 V.unop)))) (v V.unop) = _
      rw [LinearEquiv.apply_symm_apply]
      have eq : (L).obj.map f (v U.unop) = v V.unop := constantSection_restrict M f.unop 1
      exact (congrArg (a.hom.app (op (Over.mk f.unop))) eq.symm).trans w }⟩
  have component (U : S.Etaleᵒᵖ) : IsIso (ev.hom.app U) := by
    let t := Iso.refl ((L).over U.unop)
    let e := (frameSectionEquiv L G t).trans (ModuleCat.homEquiv.trans
      (LinearMap.ringLmapEquivSelf R R (G.obj.obj U)).toEquiv)
    have s : frameSection L t (1:R) = v U.unop := by
      have h := Sheaf.constToOver_comp_hom_app t (op (Over.mk (𝟙 U.unop)))
      exact ConcreteCategory.congr_hom h (1:R)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (evaluateLocal L G U.unop (v U.unop))
    rw [← s]
    exact e.bijective
  have : IsIso ((sheafToPresheaf (J) (ModuleCat.{0} R)).map ev) := NatIso.isIso_of_isIso_app ev.hom
  have : IsIso ev := isIso_of_reflects_iso ev (sheafToPresheaf (J) (ModuleCat.{0} R))
  exact asIso ev

/-- Global scalar evaluations on the represented free sheaf are in
bijection with the scalars if its covering scheme is irreducible. -/
def integralCoverScalarForms (V : S.Etale) [IrreducibleSpace V.left] :
    (coverPermutationSheaf R V ⟶ L) ≃ R := by
  let η := toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj M)
  refine (coverPermutationForms V L).trans (Equiv.ofBijective (η.app (op V)) ⟨?_,?_⟩).symm
  · exact Presheaf.injective_app_of_isLocallyInjective_const (J) η ((bot_not_cover_iff V).mpr inferInstance)
  · exact constantSection_surjective_of_irreducible M V

/-- If two summands in an internal Hom use disjoint summands of its
source, their inclusion and projection compose to zero. -/
theorem linearHomArrow_orthogonal {A B C G T : ModSheaf S R}
    (i : A ⟶ B) (j : C ⟶ A) (h : j ≫ i = 0) (g : T ⟶ G) :
    linearHomArrow i (𝟙 T) ≫ linearHomArrow j g = 0 := by
  apply Sheaf.hom_ext
  ext U x
  apply (sectionsEquiv C G U.unop).injective
  change (sectionsEquiv C G U.unop) ((sectionsEquiv C G U.unop).symm _) = _
  simp only [LinearEquiv.apply_symm_apply]
  change ((J).overPullback (ModuleCat R) U.unop).map j ≫
    (sectionsEquiv A T U.unop) ((sectionsEquiv A T U.unop).symm _) ≫ _ = _
  rw [LinearEquiv.apply_symm_apply]
  change _ = (sectionsEquiv C G U.unop) 0
  rw [map_zero]
  let F := (J).overPullback (ModuleCat.{0} R) U.unop
  change F.map j ≫ (F.map i ≫ (sectionsEquiv B T U.unop x) ≫ F.map (𝟙 T)) ≫ F.map g = 0
  rw [Category.assoc, ← F.map_comp_assoc, h, show F.map (0 : C ⟶ B) = 0 from rfl, Limits.zero_comp]

/-- If the internal Hom for the split source is represented by an
irreducible cover, its constant-source summand already accounts for every
scalar form. Hence all forms on the other summand vanish. -/
theorem splitCoverHom_scalarForms_zero [Finite R] (Z Y : S.Etale)
    [Nonempty Z.left] [IrreducibleSpace Y.left] (T : ModSheaf S R)
    (e : linearHomSheaf (L ⊞ T) (coverPermutationSheaf R Z) ≅ coverPermutationSheaf R Y) :
    ∀ a : linearHomSheaf T (coverPermutationSheaf R Z) ⟶ L, a = 0 := by
  let P := coverPermutationSheaf R Z
  let A := linearHomSheaf (L ⊞ T) P
  let B := linearHomSheaf L P
  let C := linearHomSheaf T P
  let l : Retract L (L ⊞ T) := ⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
  let r : Retract T (L ⊞ T) := ⟨biprod.inr,biprod.snd,biprod.inr_snd⟩
  let b : Retract B A := linearHomRetract l (Retract.refl P)
  let c : Retract C A := linearHomRetract r (Retract.refl P)
  have orth : c.i ≫ b.r = 0 := linearHomArrow_orthogonal biprod.snd biprod.inl biprod.inl_snd (𝟙 P)
  let allForms : (A ⟶ L) ≃ R :=
    (Iso.homCongr e (Iso.refl L)).trans (integralCoverScalarForms Y)
  have : Finite (A ⟶ L) := Finite.of_equiv R allForms.symm
  let into : (B ⟶ L) → (A ⟶ L) := fun s ↦ b.r ≫ s
  have inj : Function.Injective into := by
    intro s t eq
    simpa only [into,← Category.assoc,b.retract,Category.id_comp] using congrArg (b.i ≫ ·) eq
  let η := toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj M)
  let fromScalar : R → (B ⟶ L) := fun t ↦ (regularSourceHomIso P).hom ≫
    (coverPermutationForms Z L).symm (η.app (op Z) t)
  have scalInj : Function.Injective fromScalar := by
    intro s t h
    apply Presheaf.injective_app_of_isLocallyInjective_const (J) η ((bot_not_cover_iff Z).mpr inferInstance)
    apply (coverPermutationForms Z L).symm.injective
    exact (cancel_epi (regularSourceHomIso P).hom).mp h
  have : Finite (B ⟶ L) := Finite.of_injective _ inj
  have onto := (inj.bijective_of_nat_card_le ((Nat.card_congr allForms).le.trans
    (Nat.card_le_card_of_injective _ scalInj))).surjective
  intro a
  obtain ⟨s,hs⟩ := onto (c.r ≫ a)
  have eq := congrArg (c.i ≫ ·) hs
  simpa only [into,← Category.assoc,orth,Limits.zero_comp,c.retract,Category.id_comp] using eq.symm

end DimensionGrowth.EtaleCompactSections
