/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeometricCover
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Sites.Linear

/-! The inverse image of the arithmetic character sheaf on the full
geometric discriminant open. Both sheaves use the same finite group
and its specified character. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.AffineEtaleStalk
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "u" => etaleBaseChange f
local notation "adj" => (u).sheafAdjunctionContinuous Type Y.smallEtaleTopology X.smallEtaleTopology
local notation "P" => arithmeticPullback f Type
local notation "rep" Z:arg => representedSheaf Z

theorem representedHom_pre {V W : X.Etale} (h : V ⟶ W)
    {G : Sheaf X.smallEtaleTopology Type} (b : (rep X).obj W ⟶ G) :
    representedHom V G ((rep X).map h ≫ b) = G.obj.map h.op (representedHom W G b) := by
  let a := sheafificationAdjunction X.smallEtaleTopology Type
  exact (congrArg shrinkYonedaEquiv (a.homEquiv_naturality_left (shrinkYoneda.map h) b)).trans
    (shrinkYonedaEquiv_naturality _ _).symm

theorem representedArithmeticPullback_universal (V : Y.Etale) :
    representedHom V _ ((adj).homEquiv _ _ (representedArithmeticPullback f V).hom) =
      representedHom ((u).obj V) ((rep X).obj ((u).obj V)) (𝟙 _) := by
  change (((adj).homEquiv _ _).trans (representedHom V _))
    ((((adj).homEquiv _ _).trans (representedHom V _)).symm
      (representedHom ((u).obj V) ((rep X).obj ((u).obj V)) (𝟙 _))) = _
  exact Equiv.apply_symm_apply _ _

theorem representedArithmeticPullback_naturality {V W : Y.Etale} (h : V ⟶ W) :
    (P).map ((rep Y).map h) ≫ (representedArithmeticPullback f W).hom =
      (representedArithmeticPullback f V).hom ≫ (rep X).map ((u).map h) := by
  let eV := representedArithmeticPullback f V
  let eW := representedArithmeticPullback f W
  let g := (rep X).map ((u).map h)
  apply ((adj).homEquiv _ _).injective
  apply (representedHom V _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    representedHom_pre, representedHom_comp, representedArithmeticPullback_universal,
    representedArithmeticPullback_universal]
  change ((rep X).obj ((u).obj W)).obj.map ((u).map h).op _ = g.hom.app _ _
  exact (representedHom_pre ((u).map h) (𝟙 _)).symm.trans
    ((congrArg (representedHom ((u).obj V) _) (Category.comp_id g)).trans
      ((congrArg (representedHom ((u).obj V) _) (Category.id_comp g)).symm.trans
        (representedHom_comp _ _ _)))

def representedArithmeticIso : rep Y ⋙ P ≅ u ⋙ rep X :=
  NatIso.ofComponents (representedArithmeticPullback f) (fun h ↦ representedArithmeticPullback_naturality f h)

end DimensionGrowth.AffineEtaleStalk

namespace DimensionGrowth.ArtinSchreierTwist
open AffineEtaleStalk EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (R : Type) [CommRing R]
local notation "u" => etaleBaseChange f
local notation "A" => ModuleCat.{0} R
local notation "free" => ModuleCat.free R
local notation "sh" X:arg => presheafToSheaf (Scheme.smallEtaleTopology X) A
local notation "perm" X:arg => freeSections R X ⋙ sh X
local notation "SF" X:arg => Sheaf.composeAndSheafify (Scheme.smallEtaleTopology X) free
local notation "P" => arithmeticPullback f A

def representedFreeIso (S : Scheme.{0}) :
    representedSheaf S ⋙ SF S ≅ perm S :=
  letI := Sheaf.preservesSheafification_of_adjunction S.smallEtaleTopology (ModuleCat.adj R)
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (presheafToSheafCompComposeAndSheafifyIso S.smallEtaleTopology free) ≪≫
    (Functor.associator _ _ _).symm

/-- Geometric inverse image of the sheaf of free modules on an étale
cover, naturally in the cover and hence in every deck map. -/
def permutationArithmeticIso : perm Y ⋙ P ≅ u ⋙ perm X :=
  Functor.isoWhiskerRight (representedFreeIso R Y).symm _ ≪≫ Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _ ((u).composeAndSheafifyCompSheafPullbackIso (ModuleCat.adj R)) ≪≫
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (representedArithmeticIso f) _ ≪≫
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (representedFreeIso R X)

theorem arithmeticModulePullback_finiteLimits : PreservesFiniteLimits (P) where
  preservesFiniteLimits _ _ _ := ⟨fun {_} ↦ { preserves {_} hc := ⟨by
    apply (EtaleLinearHom.geometricStalks_conservative (X := X) (R := R)).jointlyReflectsLimit
    intro x
    let z := geometricPoint x
    exact IsLimit.mapConeEquiv (arithmeticPullbackStalk f A z).symm
      (isLimitOfPreserves (Scheme.pointSmallEtale (z ≫ f)).sheafFiber hc)⟩ }⟩

theorem arithmeticModulePullback_linear : (P).Linear R := by
  let a := (u).sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology
  have : ((u).sheafPushforwardContinuous A Y.smallEtaleTopology X.smallEtaleTopology).Linear R :=
    ⟨fun _ _ ↦ rfl⟩
  exact a.left_adjoint_linear R

variable {k A₀ S : Type} [Field k] [Fintype k] [CommRing A₀] [CommRing S]
  [Algebra k A₀] [Algebra k S] (g : Spec (.of S) ⟶ Spec (.of A₀))
  (r : A₀) (s : S) (et : Algebra.Etale A₀ (Cover k r)) (et' : Algebra.Etale S (Cover k s))
  (θ : AddChar k R)
local notation "X₀" => Spec (CommRingCat.of S)
local notation "Y₀" => Spec (CommRingCat.of A₀)
local notation "V" => siteObject k r et
local notation "W" => siteObject k s et'
local notation "pb" => arithmeticPullback g A
local notation "T" => sh Y₀ ⋙ pb
variable (b : (etaleBaseChange g).obj (siteObject k r et) ≅ siteObject k s et')
  (compatible : ∀ a : k, (etaleBaseChange g).map (siteDeck k r et a) ≫ b.hom = b.hom ≫ siteDeck k s et' a)
local notation "e₀" => (permutationArithmeticIso g R).app V ≪≫ (perm X₀).mapIso b

include compatible in
theorem geometricNormEnd_commutes :
    (e₀).hom ≫ (sh X₀).map (normEnd s et' θ) = (T).map (normEnd r et θ) ≫ (e₀).hom := by
  have : (pb).Linear R := arithmeticModulePullback_linear g R
  have : PreservesFiniteLimits (pb) := arithmeticModulePullback_finiteLimits g R
  have : (pb).Additive := (pb).additive_of_preserves_binary_products
  have squares (a : k) :
      (T).map ((freeSections R Y₀).map (siteDeck k r et a)) ≫ (e₀).hom =
        (e₀).hom ≫ (sh X₀).map ((freeSections R X₀).map (siteDeck k s et' a)) := by
    let u₀ := etaleBaseChange g
    let h := (permutationArithmeticIso g R).hom
    let a₀ := siteDeck k r et a
    let a₁ := siteDeck k s et' a
    change (perm Y₀ ⋙ pb).map a₀ ≫ h.app V ≫ (perm X₀).map b.hom =
      (h.app V ≫ (perm X₀).map b.hom) ≫ (perm X₀).map a₁
    rw [← Category.assoc,h.naturality,Category.assoc,Category.assoc]
    exact congrArg (h.app V ≫ ·) (((perm X₀).map_comp (u₀.map a₀) b.hom).symm.trans
      (((perm X₀).congr_map (compatible a)).trans ((perm X₀).map_comp b.hom a₁)))
  simp only [normEnd,Functor.map_sum,Functor.map_smul,Preadditive.comp_sum,Preadditive.sum_comp,
    Linear.smul_comp,Linear.comp_smul]
  exact Finset.sum_congr rfl (fun a _ ↦ congrArg (θ a • ·) (squares a).symm)

/-- An equivariant base change of Artin–Schreier covers transports
the image of the weighted sum of all deck translations. This statement
allows arbitrary coefficient rings and characters. -/
def geometricCharacterSheafIso :
    (pb).obj (characterSheaf r et θ) ≅ characterSheaf s et' θ := by
  have : PreservesFiniteLimits (pb) := arithmeticModulePullback_finiteLimits g R
  let c := geometricNormEnd_commutes R g r s et et' θ b compatible
  exact (PreservesImage.iso (T) (normEnd r et θ)).symm ≪≫
    (im (C := Sheaf (X₀).smallEtaleTopology A)).mapIso (Arrow.isoMk' _ _ (e₀) (e₀) c) ≪≫
      PreservesImage.iso (sh X₀) (normEnd s et' θ)

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.FixedSquareEllipticOpen
open ArtinSchreierTwist EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "t" => parameter m d e
local notation "tg" => parameter (inc m) (inc d) (inc e)
local notation "πU" => pencilOpenProjection m d e

/-- The line sheaf in the actual twisted finite dual descends from
the original parameter pencil at every coefficient level. -/
def geometricCharacterLineIso (n : ℕ) :
    (arithmeticPullback πU (ModuleCat.{0} (Level k n))).obj
      (levelSheaf t (parameterCover_etale_over k m d e) n) ≅
        levelSheaf tg (parameterCover_etale_over k (inc m) (inc d) (inc e)) n :=
  geometricCharacterSheafIso (Level k n) πU t tg _ _ _ (geometricArtinSchreierCoverIso m d e)
    (geometricArtinSchreierCoverIso_deck m d e)

end DimensionGrowth.FixedSquareEllipticOpen
