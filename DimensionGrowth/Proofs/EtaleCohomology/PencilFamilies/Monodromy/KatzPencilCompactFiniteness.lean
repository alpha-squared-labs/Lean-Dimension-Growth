/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilTwistedStrata
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzStratifiedCompactFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilWittTower
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeChartCompactification

/-! Finiteness of compact cohomology and vanishing of the first derived
inverse limit on the original geometric Witt-character pencil towers. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleLinearHom EtaleSpecialization
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
local notation "Y" => Spec (.of (Polynomial K))
local notation "geom" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "f" => pullback.snd P.projection (geom)
local notation "Z" => pullback P.projection (geom)
local notation "B" => BigEtaleSite.ofSet ({(Z), (Y)} : Set Scheme.{0})
local notation "memY" => BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton (Y)))
local notation "X" => (B).obj (Y) (memY)

/-- All compact groups of the original proper higher direct image twisted
by a finite character are finite, including at singular pencil members. -/
theorem finiteTwistedCompact_finite (i level : ℕ) {R : Type} [CommRing R] [Finite R] [Algebra ℤ_[2] R]
    (θ : AddChar k R) (a : ℕ) (ann : (2 : R)^a = 0) (d : ℕ) :
    Finite ((fourierCompactModuleFunctor (parameterLineChart K) R d).obj
      ((arithmeticPullback (geom) (ModuleCat.{0} R)).obj (P.finiteTwistedSheaf i level R θ))) := by
  let G := (arithmeticPullback (geom) (ModuleCat.{0} R)).obj (P.finiteTwistedSheaf i level R θ)
  have : IsProper (f) := MorphismProperty.pullback_snd _ _ inferInstance
  have hc := properLine_constructible (f) (2^(level+1)) i
  have strata := constructible_of_lisseStrata (B) (X) _ hc ((restrictCoeff (Y) (Int.castRingHom R)).obj G)
    (fun v ↦ P.geometricTwisted_integerLisse i level θ v)
  let p := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
  let C := EndpointOrthogonality.polynomialLineCompactification K
  have : LocallyOfFiniteType p := by
    change LocallyOfFiniteType (Spec.algebraMap K (Polynomial K))
    infer_instance
  exact BettiPhaseGraph.compactFinite_primePower C G 2 a (coefficientAnnihilator_of_ring G
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ann)) (B) (memY) strata d

variable {S : Type} [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S)
local instance (m : ℕ) : Algebra ℤ_[2] (wittCharacterLevel S m) := wittCharacterLevelScalars S m

theorem wittTwistedCompactTower_finite (i d m : ℕ) : Finite ((P.wittTwistedCompactTower i ψ K d).obj (op m)) := by
  let R := wittCharacterLevel S m
  let := Fintype.ofFinite S
  have : Finite R := Finite.of_equiv (TruncatedWittVector 2 (m+1) S) (wittCharacterTruncation S m).symm.toEquiv
  exact P.finiteTwistedCompact_finite K i m (wittLevelCharacter S m ψ) (m+1) (wittCharacterLevel_ann S m) d

theorem wittTwistedCompactTower_mittagLeffler (i d : ℕ) :
    ModuleTower.IsMittagLeffler (P.wittTwistedCompactTower i ψ K d) := by
  let T := P.wittTwistedCompactTower i ψ K d
  have (n : ℕ) : Finite (T.obj (op n)) := P.wittTwistedCompactTower_finite K ψ i d n
  exact ModuleTower.isMittagLeffler_of_isArtinian T

/-- In particular the H¹ tower has zero lim¹, as required in degree two
of the continuous compact-support Milnor sequence. -/
theorem wittTwistedCompactTower_limOne (i d : ℕ) :
    Subsingleton (ModuleTower.limOne (P.wittTwistedCompactTower i ψ K d)) :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _ (P.wittTwistedCompactTower_mittagLeffler K ψ i d)

end DimensionGrowth.Katz.ProjectivePencil
