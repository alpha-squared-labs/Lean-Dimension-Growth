/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleFrobeniusRetract
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCharacterExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

/-! The canonical Stacks Frobenius on the signed additive tower agrees,
as an operator in each degree, with its anti-invariant quadratic
permutation part after the specified additive specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom KummerSign
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Transfer
variable {R K A : Type} [CommRing R] [Field K] [NeZero (2:K)] [CommRing A]
    (u : A) (et : Algebra.Etale A (Cover u))
local notation "X" => Spec (.of A)
local notation "Sh" => ModSheaf (X) R
variable (H : ModSheaf (Spec (.of A)) R ⥤ ModuleCat.{1} K) [H.Additive] (Fr : H ⟶ H)
local notation "P" => permutationSheaf u et R
local notation "G" => signSheaf u et R
local notation "sh" => presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} R)
local notation "d" => (sh).map ((ArtinSchreierTwist.freeSections R (X)).map (deck u et))

/-- The result applies to any functorial cohomology after specialization
and therefore also after pulling the two towers back or cutting the support. -/
theorem signSheafFrobenius_charpoly [Module.Finite K (H.obj (G))] [Module.Finite K (H.obj (P))] :
    ((Fr.app (G)).hom).charpoly =
      (((Fr.app (P)).hom).restrict (signFrobenius_stable (H.map (d)) _ (Fr.naturality (d)).symm)).charpoly := by
  have split : H.map (inclusion u et R) ≫ H.map (transfer u et R) = 𝟙 _ + 𝟙 _ := by
    rw [← H.map_comp,inclusion_transfer,H.map_add,H.map_id]
  have proj : transfer u et R ≫ inclusion u et R = 𝟙 _ - (d) := by
    change (sh).map (factorThruImage _) ≫ (sh).map (image.ι _) = _
    rw [← (sh).map_comp,image.fac]
    change (sh).map (𝟙 _-_) = _
    rw [(sh).map_sub,(sh).map_id]
  apply signFrobenius_charpoly (H.map (inclusion u et R)) (H.map (transfer u et R)) (H.map (d)) split
    (by rw [← H.map_comp,proj,H.map_sub,H.map_id]) _ _ (Fr.naturality (d)).symm (Fr.naturality _).symm
end Transfer

variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
local notation "X" => Spec (.of A)
local notation "Λ" => Integral k
local notation "Sh" => ModSheaf (X) (Λ)
variable (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k)) (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f))
    (i : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "j" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "Hc" => compactSupportSheafCohomology (Λ) f J Ω i
local notation "L" => stacksCharacterLimit ι ψ
local notation "tw" => KummerSign.tensorDiagram D
local notation "liftH" => (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((j) ⋙ (Hc))

def stacksKummerRealization : (Sh) ⥤ ModuleCat.{1} Coeff := (tw) ⋙ (liftH) ⋙ (L)

local notation "H" => stacksKummerRealization (Ω := Ω) D f J i ι ψ

instance : (H).Additive := by
  have := compactSupportSheafCohomology_additive (Λ) f J Ω i
  let limV : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ ModuleCat.{1} (Λ) := lim
  have : PreservesBinaryBiproducts limV := preservesBinaryBiproducts_of_preservesBinaryProducts _
  have : limV.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
  have : e.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  have : PreservesBinaryBiproducts e := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : e.Additive := Functor.additive_of_preservesBinaryBiproducts _
  change ((tw) ⋙ (liftH) ⋙ limV ⋙ e).Additive
  infer_instance

variable (p a : ℕ) [Fact p.Prime] [CharP F p] (q : Fintype.card F = p^a)
local notation "Fr" => compactSupportSheafFrobenius (Λ) f J Ω p a q i

def stacksKummerFrobenius : (H) ⟶ (H) :=
  Functor.whiskerLeft (tw) (Functor.whiskerRight
    ((Functor.whiskeringRight ℕᵒᵖ _ _).map (Functor.whiskerLeft (j) (Fr))) (L))

local notation "w" => stacksKummerFrobenius (Ω := Ω) D f J i ι ψ p a q
local notation "G" => signSheaf u et (Λ)
local notation "P" => permutationSheaf u et (Λ)
local notation "deckMap" => (presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (Λ))).map ((ArtinSchreierTwist.freeSections (Λ) (X)).map (deck u et))

theorem stacksKummerFrobenius_charpoly [Module.Finite Coeff ((H).obj (G))] [Module.Finite Coeff ((H).obj (P))] :
    (((w).app (G)).hom).charpoly = ((((w).app (P)).hom).restrict
      (signFrobenius_stable ((H).map (deckMap)) _ ((w).naturality (deckMap)).symm)).charpoly :=
  signSheafFrobenius_charpoly u et (H) (w)

end DimensionGrowth.Deligne
