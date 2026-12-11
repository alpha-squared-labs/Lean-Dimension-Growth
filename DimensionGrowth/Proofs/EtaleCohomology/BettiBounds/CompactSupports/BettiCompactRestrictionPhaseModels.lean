/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionChartLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderTower

/-! Arithmetic affine section substitutions preserve the actual Artin–Schreier
lattice and the marked Kummer lattice. Their geometric charts therefore satisfy
the coefficient comparison used for complementary compact ranks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {A C : Type} [CommRing A] [Nontrivial A] [Algebra L A] [ConnectedSpace (Spec (.of A))]
  [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
  [CommRing C] [Nontrivial C] [Algebra L C] [ConnectedSpace (Spec (.of C))]
  [IsIntegral (Spec (.of C))] [IsNormal (Spec (.of C))] [IsNoetherianRing C]
  (φ : A →ₐ[L] C) (P : A) (Q : C) (eqP : φ P = Q) (odd : ringChar k ≠ 2)
  (x : GeometricPoint (Spec (.of A))) (y : GeometricPoint (Spec (.of C)))
  (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (hC : B.Contains (Spec (.of C)))
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
local notation "S" => B.obj (Spec (.of A)) hA
local notation "T" => B.obj (Spec (.of C)) hC
local notation "F" => orderPhaseAdicSheaf (L:=L) ι ψ P x B hA
local notation "G" => orderPhaseAdicSheaf (L:=L) ι ψ Q y B hC
local notation "v" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "pull" R:arg g:arg => etaleModuleInverseImage.{0,0} R g
local notation "Λ" n:arg => ZMod (2^(n+1))
local instance restrictionModelNoeth (R : Type) [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0}) (h : B.Contains (Spec (.of R))) :
    IsNoetherian (B.obj (Spec (.of R)) h).obj := inferInstanceAs (IsNoetherian (Spec (.of R)))

include eqP odd shV shT in
def phaseSectionArithmeticTowerIso :
    LAdicSheaf.padicTower B (S) 2 (F) ⋙ pull ℤ_[2] (v) ≅ LAdicSheaf.padicTower B (T) 2 (G) :=
  orderPhaseAdic_geometricTowerIso (L:=L) ι ψ P x B hA φ Q eqP odd ≪≫
    orderPhaseDiagram_dyadicTowerIso (L:=L) ι ψ Q y B hC odd

variable {X Y : Scheme.{0}} (a : X ⟶ Spec (.of A)) (b : Y ⟶ Spec (.of C)) (i : Y ⟶ X) (w : b ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = i ≫ a)

include eqP odd w in
def phaseSectionGeometricLevels (n : ℕ) :
    (pull (Λ n) b).obj (LAdicSheaf.etaleLevel B (T) 2 (G) n) ≅
      (pull (Λ n) i).obj ((pull (Λ n) a).obj (LAdicSheaf.etaleLevel B (S) 2 (F) n)) :=
  chartRestrictionResidueIso_of_arithmetic (adj:=adj) (shV:=shV) (shT:=shT) B (S) (T) (F) (G) a b i (v) w
    (phaseSectionArithmeticTowerIso (L:=L) ι ψ φ P Q eqP odd x y B hA hC) n

variable (u : A) (w' : C) (hu : IsUnit u) (hw : IsUnit w') (twoA : IsUnit (2:A)) (twoC : IsUnit (2:C))
    (eqU : φ u = w')
local notation "Fₛ" => signedOrderAdicSheaf (L:=L) ι ψ P u hu twoA x B hA
local notation "Gₛ" => signedOrderAdicSheaf (L:=L) ι ψ Q w' hw twoC y B hC

include eqP eqU odd shV shT in
def signedSectionArithmeticTowerIso :
    LAdicSheaf.padicTower B (S) 2 (Fₛ) ⋙ pull ℤ_[2] (v) ≅ LAdicSheaf.padicTower B (T) 2 (Gₛ) := by
  let eu := (KummerSign.cover_finiteEtale u hu twoA).1
  let ew := (KummerSign.cover_finiteEtale w' hw twoC).1
  exact signedOrderAdic_geometricTowerIso (L:=L) ι ψ P u hu twoA eu x B hA φ Q w' eqP eqU ew odd ≪≫
    signedOrderDiagram_dyadicTowerIso (L:=L) ι ψ Q w' hw twoC ew y B hC odd

include eqP eqU odd w in
def signedSectionGeometricLevels (n : ℕ) :
    (pull (Λ n) b).obj (LAdicSheaf.etaleLevel B (T) 2 (Gₛ) n) ≅
      (pull (Λ n) i).obj ((pull (Λ n) a).obj (LAdicSheaf.etaleLevel B (S) 2 (Fₛ) n)) :=
  chartRestrictionResidueIso_of_arithmetic (adj:=adj) (shV:=shV) (shT:=shT) B (S) (T) (Fₛ) (Gₛ) a b i (v) w
    (signedSectionArithmeticTowerIso (L:=L) ι ψ φ P Q eqP odd x y B hA hC u w' hu hw twoA twoC eqU) n

end DimensionGrowth.BettiPhaseGraph
