/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativePostnikovRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness

/-! Arithmetic realizability for the abutment of the relative compact
Leray filtration. Only the ordinary iterated rows on its diagonal need
companions. The intermediate truncations need finite lisse precision
levels on the parameter open where the fundamental group acts. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {W S : Scheme.{0}} [IrreducibleSpace S] (unib : IsGeometricallyUnibranch S) (x : GeometricPoint S)
    {K : Type} [Field K] [Finite K] (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "real" D:arg => isRealizableCharacterTower ι ψ x f (D)
local notation "lf" D:arg => FiniteLissePrecisionAt ι ψ x (D)
local notation "F" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))

variable (g : W ⟶ S) (J : CompactificationOf (Over.mk g))
local notation "ShW" => EtaleModules.{0,0} (O) W
local notation "ShS" => EtaleModules.{0,0} (O) S
local notation "t" => DerivedCategory.Plus.TStructure.t (C:=ShW)
local notation "Φ" => derivedLowerShriek.{0,0} g J (O)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (ShS) (i)
variable (D : ℕᵒᵖ ⥤ DerivedCategory.Plus (EtaleModules.{0,0} (characterOrder ι ψ) W))
local notation "cut" b:arg i:arg => D ⋙ (t).truncLT (b) ⋙ (Φ) ⋙ H i
local notation "row" a:arg b:arg => D ⋙ DerivedCategory.Plus.homologyFunctor (ShW) (b) ⋙ lowerShriekHomology (O) g J (a)
local notation "total" i:arg => D ⋙ (Φ) ⋙ H i

include unib in
/-- The finite diagonal of ordinary relative direct images gives the
arithmetic companion of the actual total compact row. Boundedness below by
zero holds for the inner compact direct image of any sheaf. -/
theorem characterLeray_totalRow (i : ℕ) (ge : ∀ d, (D.obj d).IsGE 0)
    (mid : ∀ b : ℕ, b ≤ i → lf (cut ((b:ℤ)+1) i))
    (rows : ∀ b : ℕ, b ≤ i → lf (row ((i:ℤ)-b) b) ∧ real (row ((i:ℤ)-b) b))
    (tot : lf (total i)) : real (total i) := by
  have stage : ∀ b : ℕ, b ≤ i → real (cut ((b:ℤ)+1) i) := by
    intro b
    induction b with
    | zero =>
      intro hi
      let a : (cut (0+1) i) ⟶ (row ((i:ℤ)-0) 0) :=
        Functor.whiskerLeft D (relativePostnikovProjection (R:=O) g J ((i:ℤ)-0) 0 i (by omega))
      have : ∀ d, IsIso (a.app d) := by
        intro d
        let E := (D.obj d)
        have geE : (t).IsGE E 0 := ge d
        have geL : (t).IsGE (((t).truncLT (0+1)).obj E) 0 := inferInstance
        have := ((t).isGE_iff_isIso_truncGEπ_app 0 _).mp geL
        dsimp only [a,relativePostnikovProjection,Functor.whiskerLeft_app,Functor.whiskerRight_app,NatTrans.comp_app,Functor.comp_map]
        infer_instance
      have := NatIso.isIso_of_isIso_app a
      exact characterTower_realizable_of_iso ι ψ unib x f (asIso a).symm (rows 0 hi).1 (mid 0 hi) (rows 0 hi).2
    | succ b ih =>
      intro le
      let c : ℤ := (b+1:ℕ)
      have hb : b ≤ i := by omega
      let α := Functor.whiskerLeft D (relativePostnikovInclusion (R:=O) g J c i)
      let β := Functor.whiskerLeft D (relativePostnikovProjection (R:=O) g J ((i:ℤ)-c) c i (by omega))
      obtain ⟨l,realRow⟩ := rows (b+1) le
      exact isRealizableCharacterTower_of_exact ι ψ unib x f α β (mid b hb).lisse (mid (b+1) le).lisse
        l.lisse (mid b hb).finite (mid (b+1) le).finite l.finite
        (fun d ↦ relativePostnikov_stalkExact (R:=O) g J x ((i:ℤ)-c) c i (by omega) (D.obj d)) (ih hb) realRow
  let α : (cut ((i:ℤ)+1) i) ⟶ (total i) :=
    Functor.whiskerLeft D (Functor.whiskerRight ((t).truncLTι ((i:ℤ)+1)) ((Φ) ⋙ H i))
  have : ∀ d, IsIso (α.app d) := fun d ↦ isIso_homology_derivedLowerShriek_map_truncLEι (O) g J (D.obj d) i i le_rfl
  have := NatIso.isIso_of_isIso_app α
  exact characterTower_realizable_of_iso ι ψ unib x f (asIso α) (mid i le_rfl) tot (stage i le_rfl)

end DimensionGrowth.Deligne
