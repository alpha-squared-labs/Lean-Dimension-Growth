/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderSelectedFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightStalkFibreComparison
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphTower

/-! Stalk Frobenius of the relative compact direct image on an affine
arithmetic fibre, first on the positive integral character-order levels and
then on the original universal group-ring levels. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius CategoryTheory.Limits
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
  KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

section Fibre
variable {R : Type} [CommRing R] (ρ : ℤ_[2] →+* R) {E Ω : Type} [Field E] [Fintype E]
    [Field Ω] [IsAlgClosed Ω] [Algebra E Ω] {X Y V : Scheme.{0}} [IsNoetherian V]
    {f : X ⟶ Y} {s : Spec (.of E) ⟶ Y} {t : V ⟶ X} {g : V ⟶ Spec (.of E)}
    (sq : IsPullback t g f s) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (J : CompactificationOf (Over.mk f)) (L : CompactificationOf (Over.mk g))
    (p q : ℕ) [Fact p.Prime] [CharP E p] [CharP Ω p] (card : Fintype.card E = p^q)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X) (tors : ∀ m, dyadicTorsionModules R X (D.obj m))
    {D' : ℕᵒᵖ ⥤ EtaleModules.{0,0} R V} (native : D ⋙ etaleModuleInverseImage.{0,0} R t ≅ D')
local notation "row" i:arg => D ⋙ lowerShriekHomology R f J (i:ℤ)
local notation "Fr" => geometricFrobeniusStalkFunctor (ModuleCat.{1} R) Ω p q card s
local notation "φ" i:arg => compactSupportSheafFrobenius R g L Ω p q card (i:ℤ)
include ρ tors sq native in
private theorem rowStalk_nativeFibre (i : ℕ) :
    ∃ e : (row i) ⋙ rationalPointStalkFunctor.{0,0} R Ω s ≅ D' ⋙ compactSupportSheafCohomology R g L Ω i,
      Functor.whiskerLeft (row i) (Fr) ≫ e.hom = e.hom ≫ Functor.whiskerLeft D' (φ i) := by
  obtain ⟨base,comm⟩ := relativeCompactRow_stalkFrobenius (Ω:=Ω) ρ sq J L p q card D tors i
  refine ⟨base ≪≫ Functor.isoWhiskerRight native _,NatTrans.ext (funext fun j ↦ ?_)⟩
  exact comm_comp_of_comm (NatTrans.congr_app comm j) (((φ i).naturality (native.hom.app j)).symm)
end Fibre

private theorem changeFibreCoordinates {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (F : C ⥤ T) (G : D ⥤ T) {A B : C} {V W : D} (a : A ⟶ A) (b : B ⟶ B) (v : V ⟶ V) (w : W ⟶ W)
    (e : A ≅ B) (g : V ≅ W) (ce : a ≫ e.hom = e.hom ≫ b) (cg : v ≫ g.hom = g.hom ≫ w)
    (c : F.obj B ≅ G.obj W) (hc : F.map b ≫ c.hom = c.hom ≫ G.map w) :
    ∃ out : F.obj A ≅ G.obj V, F.map a ≫ out.hom = out.hom ≫ G.map v := by
  let d := comp_inv_eq_inv_comp_of_hom_comm g g _ _ cg
  have ce' := (F.map_comp _ _).symm.trans ((F.congr_map ce).trans (F.map_comp _ _))
  have cg' := (G.map_comp _ _).symm.trans ((G.congr_map d).trans (G.map_comp _ _))
  exact ⟨F.mapIso e ≪≫ c ≪≫ G.mapIso g.symm,comm_comp_of_comm ce' (comm_comp_of_comm hc cg')⟩

variable {k A B E : Type} [Field k] [Fintype k] [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    [Algebra k A] [Algebra k B] [Field E] [Fintype E] [IsNoetherian (Spec (.of B))]
    (α : A →+* B) (base : ∀ c, α (algebraMap k A c) = algebraMap k B c) {Y : Scheme.{0}}
    {f : Spec (.of A) ⟶ Y} {g : Spec (.of B) ⟶ Spec (.of E)} {s : Spec (.of E) ⟶ Y}
    (sq : IsPullback (Spec.map (CommRingCat.ofHom α)) g f s)
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (J : CompactificationOf (Over.mk f)) (L : CompactificationOf (Over.mk g))
    (r u : A) (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover (α u))) (odd : ringChar k ≠ 2)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "inc" => algebraMap (Kχ) Coeff
local notation "sp" => stacksCharacterLimit ι ψ
local notation "z" => Spec.map (CommRingCat.ofHom α)
local notation "up" M:arg R:arg => sheafCompose (Scheme.smallEtaleTopology (Spec (.of M))) (ModuleCat.uliftFunctor.{1,0} R)
local notation "D" => signedTower (k:=k) r u et ⋙ T.selector (Λ)
local notation "D'" => signedTower (k:=k) (α r) (α u) et' ⋙ (T.pull (z)).selector (Λ)
local notation "V" => selectedOrderDiagram r u T ι ψ et
local notation "V'" => selectedOrderDiagram (α r) (α u) (T.pull (z)) ι ψ et'
local notation "row" R:arg i:arg => lowerShriekHomology R f J (i:ℤ)
local notation "st" R:arg => rationalPointStalkFunctor.{0,0} R (Alg E) s
local notation "Fr" R:arg => geometricFrobeniusStalkFunctor (ModuleCat.{1} R) (Alg E) p q card s
local notation "w" => Functor.whiskerLeft
local notation "field" => (lim : (ℕᵒᵖ ⥤ _) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (Q) ⋙ ModuleCat.extendScalars.{0,0,1} (inc)
include base sq odd et' L in
/-- The original field of the character suffices for the closed-point
operators of the relative compact rows. The isomorphism compares the
two stalks themselves after inverse limit and scalar extension. -/
theorem orderRelativeStalk_frobeniusCoordinates (i : ℕ) :
    ∃ e : (field).obj (((V) ⋙ (row (O) i)) ⋙ (st (O))) ≅
        (sp).obj ((((D) ⋙ (up A (Λ))) ⋙ (row (Λ) i)) ⋙ (st (Λ))),
      (field).map (w ((V) ⋙ (row (O) i)) (Fr (O))) ≫ e.hom =
      e.hom ≫ (sp).map (w (((D) ⋙ (up A (Λ))) ⋙ (row (Λ) i)) (Fr (Λ))) := by
  let order := ScalarDilation.graphSelectedTower_baseChange α base r u (α r) (α u) rfl rfl et et' T ι ψ odd
  obtain ⟨a,ca⟩ := rowStalk_nativeFibre (Ω:=Alg E) (algebraMap ℤ_[2] (O)) sq J L p q card (V)
    (fun j ↦ ⟨j.unop+1,selectedOrderDiagram_exponent r u T ι ψ et j⟩) order i
  let signed := cutCoefficientTowerIso
    (signedTower_baseChange (k:=k) α base r u (α r) (α u) rfl rfl et et') (T.selectorBaseChange (z) (Λ))
  let native := Functor.isoWhiskerLeft (D) (liftedModuleInverseImage (Λ) (z)) ≪≫
    Functor.isoWhiskerRight signed (up B (Λ))
  have : (up A (Λ)).Additive := (up A (Λ)).additive_of_preserves_binary_products
  let coeff := tensorCoefficientRight (signSheaf u et (Λ)) ⋙ T.selector (Λ) ⋙ (up A (Λ))
  obtain ⟨b,cb⟩ := rowStalk_nativeFibre (Ω:=Alg E) (algebraMap ℤ_[2] (Λ)) sq J L p q card ((D) ⋙ (up A (Λ)))
    (fun j ↦ ⟨j.unop,coefficientAnnihilator_map coeff (fourierIntegralLevelDiagram_annihilator (k:=k) r j.unop)⟩) native i
  obtain ⟨c,hc⟩ := selectedOrder_frobeniusCoordinates (Ω:=Alg E) (α r) (α u) (T.pull (z)) ι ψ et' odd g L (i:ℤ) p q card
  exact changeFibreCoordinates (field) (sp) _ _ _ _ a b ca cb c hc

end DimensionGrowth.Deligne
