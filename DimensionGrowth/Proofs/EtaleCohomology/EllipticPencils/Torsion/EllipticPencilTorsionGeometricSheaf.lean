/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionBaseExtensionPoints
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionGeometricStalk
public import Mathlib.Algebra.Category.Ring.Constructions

/-! Base change of the finite étale torsion schemes and of their represented
small-site sheaves on the geometric parameter open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct Classical
namespace DimensionGrowth.AffineEtaleStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EtaleCompactSections

def representedHom {X : Scheme.{0}} (V : X.Etale) (G : Sheaf X.smallEtaleTopology Type) :
    ((representedSheaf X).obj V ⟶ G) ≃ G.obj.obj (op V) :=
  ((sheafificationAdjunction _ _).homEquiv _ G).trans shrinkYonedaEquiv

theorem representedHom_comp {X : Scheme.{0}} (V : X.Etale) {G H : Sheaf X.smallEtaleTopology Type}
    (f : (representedSheaf X).obj V ⟶ G) (g : G ⟶ H) :
    representedHom V H (f ≫ g) = g.hom.app (op V) (representedHom V G f) := by
  change shrinkYonedaEquiv (((sheafificationAdjunction _ _).homEquiv _ H) (f ≫ g)) = _
  exact (congrArg shrinkYonedaEquiv ((sheafificationAdjunction _ _).homEquiv_naturality_right f g)).trans (shrinkYonedaEquiv_comp _ _)

/-- Arithmetic inverse image preserves the sheafification of small-universe
Yoneda, on schemes whose sites are only locally small in that universe. -/
def representedArithmeticPullback {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Etale) :
    (arithmeticPullback f Type).obj ((representedSheaf Y).obj V) ≅
      (representedSheaf X).obj ((etaleBaseChange f).obj V) := by
  let u := etaleBaseChange f
  let J := Y.smallEtaleTopology
  let K := X.smallEtaleTopology
  let adj := u.sheafAdjunctionContinuous Type J K
  let H := sheafToPresheaf K Type ⋙ (evaluation X.Etaleᵒᵖ Type).obj (op (u.obj V))
  let left : H.CorepresentableBy ((arithmeticPullback f Type).obj ((representedSheaf Y).obj V)) := {
    homEquiv := fun {G} ↦ (adj.homEquiv _ G).trans (representedHom V _)
    homEquiv_comp := fun g i ↦ by
      exact (congrArg (representedHom V _) (adj.homEquiv_naturality_right i g)).trans (representedHom_comp _ _ _) }
  let right : H.CorepresentableBy ((representedSheaf X).obj (u.obj V)) := {
    homEquiv := fun {G} ↦ representedHom (u.obj V) G
    homEquiv_comp := fun g i ↦ representedHom_comp (u.obj V) i g }
  exact left.uniqueUpToIso right

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S B C : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra S C]
  (et : Algebra.Etale R B) (et' : Algebra.Etale S C) (e : S ⊗[R] B ≃ₐ[S] C)
local notation "π₀" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "v" => Spec.map (CommRingCat.ofHom (EllipticHalving.baseChartRingMap e))
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "q" => Spec.map (CommRingCat.ofHom (algebraMap S C))

theorem etaleChartBasePullback : IsPullback v q p π₀ := by
  have po : IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom (algebraMap S C)) (CommRingCat.ofHom (EllipticHalving.baseChartRingMap e)) := (CommRingCat.isPushout_tensorProduct R S B).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toCommRingCatIso (by simp) (by simp)
    (by ext r; exact e.commutes r) (by ext; rfl)
  exact po.op.map Scheme.Spec

/-- The scheme base change is computed on the actual affine charts. -/
def etaleChartBaseIso : (etaleBaseChange π₀).obj (siteObject R B et) ≅ siteObject S C et' := by
  let pb := etaleChartBasePullback e
  let u := pb.isoPullback
  exact MorphismProperty.Over.isoMk u.symm (by exact pb.isoPullback_inv_snd)

def representedBaseChange :
    (arithmeticPullback π₀ Type).obj (sheaf R B et) ≅ sheaf S C et' :=
  representedArithmeticPullback π₀ (siteObject R B et) ≪≫
    (representedSheaf _).mapIso (etaleChartBaseIso et et' e)

end DimensionGrowth.AffineEtaleStalk

namespace DimensionGrowth.EllipticHalving
open EllipticQuadraticPointCount (curve)
variable {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] [Algebra R S]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
  (a' b' c' i' : S) (half' : 2*i'=1) (smooth' : (curve a' b' c').IsElliptic)
  (ha : algebraMap R S a = a') (hb : algebraMap R S b = b') (hc : algebraMap R S c = c') (hi : algebraMap R S i = i')

def fullAlgebraBaseOfEq (n : ℕ) :
    S ⊗[R] fullAlgebra a b c i half smooth n ≃ₐ[S] fullAlgebra a' b' c' i' half' smooth' n := by
  subst a' b' c' i'
  exact fullAlgebraBaseChart a b c i half smooth n

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections AffineEtaleStalk
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "A" => Ring m d e
local notation "S" => Ring (inc m) (inc d) (inc e)
local notation "W" => equation m d e
local notation "Wg" => equation (inc m) (inc d) (inc e)
local notation "ρ" => geometricParameterRingMap m d e
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "B" n:arg => fullTorsionAlgebra m d e n
local notation "C" n:arg => fullTorsionAlgebra (inc m) (inc d) (inc e) n

theorem geometricParameterRingMap_half : ρ (halfScalar m d e) = halfScalar (inc m) (inc d) (inc e) := by
  have left : 2 * ρ (halfScalar m d e) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg ρ (halfScalar_spec m d e)
  have right := halfScalar_spec (inc m) (inc d) (inc e)
  linear_combination (halfScalar (inc m) (inc d) (inc e)) * left - (ρ (halfScalar m d e)) * right

def geometricFullTorsionAlgebra (n : ℕ) :
    letI := (ρ).toAlgebra
    S ⊗[A] B n ≃ₐ[S] C n :=
  letI := (ρ).toAlgebra
  let eq := geometricParameterRingMap_equation m d e
  EllipticHalving.fullAlgebraBaseOfEq (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e)
    (Wg).a₂ (Wg).a₄ (Wg).a₆ (halfScalar (inc m) (inc d) (inc e))
    (halfScalar_spec (inc m) (inc d) (inc e)) (normalizedElliptic (inc m) (inc d) (inc e))
    (congrArg WeierstrassCurve.a₂ eq) (congrArg WeierstrassCurve.a₄ eq)
    (congrArg WeierstrassCurve.a₆ eq) (geometricParameterRingMap_half m d e) n

/-- Inverse image of the actual underlying finite torsion sheaf is represented
by the full geometric torsion algebra, on the entire geometric open. -/
def geometricTorsionUnderlyingSheafIso (n : ℕ) :
    (arithmeticPullback (pencilOpenProjection m d e) Type).obj
      ((sheafCompose (Spec (CommRingCat.of A)).smallEtaleTopology (forget (ModuleCat.{0} (ZMod (2^n))))).obj
        (torsionModuleSheaf m d e n)) ≅
    (sheafCompose (Spec (CommRingCat.of S)).smallEtaleTopology (forget (ModuleCat.{0} (ZMod (2^n))))).obj
      (torsionModuleSheaf (inc m) (inc d) (inc e) n) := by
  letI := (ρ).toAlgebra
  exact (arithmeticPullback (pencilOpenProjection m d e) Type).mapIso
    ((torsionPointModules m d e n).underlyingSheafIso inferInstance) ≪≫
    representedBaseChange (et := (inferInstance : Algebra.Etale A (B n))) (et' := (inferInstance : Algebra.Etale S (C n)))
      (geometricFullTorsionAlgebra m d e n) ≪≫
    ((torsionPointModules (inc m) (inc d) (inc e) n).underlyingSheafIso inferInstance).symm

end DimensionGrowth.FixedSquareEllipticOpen
