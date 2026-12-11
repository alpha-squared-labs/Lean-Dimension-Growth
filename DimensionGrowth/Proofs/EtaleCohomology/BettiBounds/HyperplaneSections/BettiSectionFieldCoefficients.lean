/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFieldExtension
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionChartLevels
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison

/-! At a finite-field specialization the ambient family still carries its
original coefficients. Their geometric residue sheaves agree with those of
the extended finite model, for both characters and every modulus. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology CategoryTheory.MonoidalCategory
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option maxHeartbeats 75000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0})
    [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
        (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
    [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pb" R:arg g:arg => etaleModuleInverseImage.{0,0} R g

def geometricModelResidueIso {S T : B.Scheme} [IsNoetherian S.obj] [IsNoetherian T.obj]
    (F : LAdicSheaf.{0,1} B S 2) (G : LAdicSheaf.{0,1} B T 2) {Z : Scheme.{0}} (s : Z ⟶ S.obj) (t : Z ⟶ T.obj)
    (e : LAdicSheaf.padicTower B S 2 F ⋙ pb ℤ_[2] s ≅ LAdicSheaf.padicTower B T 2 G ⋙ pb ℤ_[2] t) (n : ℕ) :
    (pb (Λ n) s).obj (LAdicSheaf.etaleLevel B S 2 F n) ≅ (pb (Λ n) t).obj (LAdicSheaf.etaleLevel B T 2 G n) := by
  let π := PadicInt.toZModPow (p:=2) (n+1)
  let R := etaleModuleRestrictScalars π Z
  have : R.Full := full_etaleModuleRestrictScalars_of_surjective (ρ:=π) Z (ZMod.ringHom_surjective π)
  let a := (sheafEquivRestrictScalarsIso B S.obj S.property π).app (F.level n)
  let b := (sheafEquivRestrictScalarsIso B T.obj T.property π).app (G.level n)
  exact R.preimageIso (((etaleModuleInverseImageRestrictScalars π s).app _).symm ≪≫
    (pb ℤ_[2] s).mapIso a ≪≫ e.app (op n) ≪≫ (pb ℤ_[2] t).mapIso b.symm ≪≫
    (etaleModuleInverseImageRestrictScalars π t).app _)

variable {k L M : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field L] [Fintype L] [Algebra k L] [Field M] [Fintype M] [Algebra k M]
    {A C D : Type} [CommRing A] [Nontrivial A] [Algebra L A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    [ConnectedSpace (Spec (.of A))] [IsNoetherianRing A]
    [CommRing C] [Nontrivial C] [Algebra M C] [IsIntegral (Spec (.of C))] [IsNormal (Spec (.of C))]
    [ConnectedSpace (Spec (.of C))] [IsNoetherianRing C]
    [CommRing D] [Nontrivial D] [IsNoetherian (Spec (.of D))] [ak : Algebra k D] [Algebra L D] [Algebra M D]
    [tl : IsScalarTower k L D] [tm : IsScalarTower k M D]
    (a : A →ₐ[L] D) (c : C →ₐ[M] D) (P : A) (Q : C) (val : D) (hP : a P = val) (hQ : c Q = val)
    (x : GeometricPoint (Spec (.of A))) (y : GeometricPoint (Spec (.of C)))
    (hA : B.Contains (Spec (.of A))) (hC : B.Contains (Spec (.of C))) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" => sheafCompose (Spec (.of D)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "res" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (Spec (.of D))
local notation "spec" g:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom g))
local notation "S" => B.obj (Spec (.of A)) hA
local notation "T" => B.obj (Spec (.of C)) hC
local notation "F" => orderPhaseAdicSheaf (L:=L) ι ψ P x B hA
local notation "G" => orderPhaseAdicSheaf (L:=M) ι ψ Q y B hC
local instance modelNoeth (E : Type) [CommRing E] [IsNoetherianRing E] (h : B.Contains (Spec (.of E))) :
    IsNoetherian (B.obj (Spec (.of E)) h).obj := inferInstanceAs (IsNoetherian (Spec (.of E)))

include hP hQ ak tl tm odd in
def geometryResidue_changeField (n : ℕ) :
    (pb (Λ n) (spec a)).obj (LAdicSheaf.etaleLevel B (S) 2 (F) n) ≅
      (pb (Λ n) (spec c)).obj (LAdicSheaf.etaleLevel B (T) 2 (G) n) := by
  apply geometricModelResidueIso (adj:=adj) (shV:=shV) (shT:=shT) B (F) (G)
  exact orderPhaseAdic_geometricTowerIso (L:=L) ι ψ P x B hA a val hP odd ≪≫
    Functor.isoWhiskerLeft Deligne.positivePrecision (Functor.isoWhiskerRight
      (orderTraceDiagram_changeField ι ψ L M val odd) ((up) ⋙ (res))) ≪≫
    (orderPhaseAdic_geometricTowerIso (L:=M) ι ψ Q y B hC c val hQ odd).symm

variable (u : A) (v : C) (w : D) (hu : IsUnit u) (hv : IsUnit v) (twoA : IsUnit (2:A)) (twoC : IsUnit (2:C))
    (au : a u = w) (cv : c v = w) (ew : Algebra.Etale D (KummerSign.Cover w))
local notation "Fₛ" => signedOrderAdicSheaf (L:=L) ι ψ P u hu twoA x B hA
local notation "Gₛ" => signedOrderAdicSheaf (L:=M) ι ψ Q v hv twoC y B hC

include hP hQ ak tl tm odd au cv ew in
def signedGeometryResidue_changeField (n : ℕ) :
    (pb (Λ n) (spec a)).obj (LAdicSheaf.etaleLevel B (S) 2 (Fₛ) n) ≅
      (pb (Λ n) (spec c)).obj (LAdicSheaf.etaleLevel B (T) 2 (Gₛ) n) := by
  apply geometricModelResidueIso (adj:=adj) (shV:=shV) (shT:=shT) B (Fₛ) (Gₛ)
  let eu := (KummerSign.cover_finiteEtale u hu twoA).1
  let ev := (KummerSign.cover_finiteEtale v hv twoC).1
  let W := (up) ⋙ tensorRight ((up).obj (KummerSign.signSheaf w ew (O))) ⋙ (res)
  exact signedOrderAdic_geometricTowerIso (L:=L) ι ψ P u hu twoA eu x B hA a val w hP au ew odd ≪≫
    Functor.isoWhiskerLeft Deligne.positivePrecision (Functor.isoWhiskerRight
      (orderTraceDiagram_changeField ι ψ L M val odd) W) ≪≫
    (signedOrderAdic_geometricTowerIso (L:=M) ι ψ Q v hv twoC ev y B hC c val w hQ cv ew odd).symm

end DimensionGrowth.BettiPhaseGraph
