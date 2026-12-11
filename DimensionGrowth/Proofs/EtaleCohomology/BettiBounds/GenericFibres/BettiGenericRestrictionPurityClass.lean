/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionPurity

/-! The support isomorphisms for a finite locally constant sheaf on a
smooth divisor are induced by a single degree-two Yoneda class. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImageSheafPullbackMonoidal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {N : ℕ}
local notation "R" => ZMod N
local notation "M" Y:arg => EtaleModules.{0,0} R Y
local notation "I" f:arg => etaleModuleInverseImage.{0,0} R f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} R f
local notation "unit" Y:arg => unitSheaf (X := Y) N
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology (ModuleCat.{1} R) := hasSheafifyEtale Y R
local instance (Y : Scheme.{0}) : MonoidalCategory (M Y) := etaleModuleMonoidalCategory.{0,0} R Y
local instance (Y : Scheme.{0}) : BraidedCategory (M Y) := etaleModuleBraidedCategory.{0,0} R Y
local instance (S : Scheme.{0}) (V : S.Etale) :
    HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{1} R) := by
  have := Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,0,1} (S.smallEtaleTopology.over V) R
  infer_instance

private theorem slide {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {A B U E F G : C} {q c : ℕ} (x : Ext A B q) (a : Ext B U 0)
    (a₀ : Ext A E 0) (w : Ext E U q) (b : Ext U F 0) (γ : Ext F G c)
    (eq : x.comp a (add_zero q) = a₀.comp w (zero_add q)) :
    x.comp ((a.comp b (zero_add 0)).comp γ (zero_add c)) rfl =
      a₀.comp ((w.comp b (add_zero q)).comp γ rfl) (zero_add (q+c)) := by
  calc
    _ = ((x.comp a (add_zero q)).comp b (add_zero q)).comp γ rfl := by
      simp only [Ext.comp_assoc_of_second_deg_zero]
    _ = ((a₀.comp w (zero_add q)).comp b (add_zero q)).comp γ rfl := by rw [eq]
    _ = _ := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)]

variable (N) in
/-- A single actual class furnishes purity with the given coefficients in
every degree and for every test sheaf. -/
theorem exists_smoothDivisorGysinClassModulus {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hN : IsUnit (N:Ω))
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : M X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith R X.smallEtaleTopology
      (fun E ↦ Module.Free R E ∧ Module.Finite R E) F) :
    ∃ σ : Ext ((D i).obj ((I i).obj F)) F 2, ∀ (G : M Z) (q : ℕ),
      Function.Bijective (fun x : Ext G ((I i).obj F) q ↦ (x.mapExactFunctor (D i)).comp σ rfl) := by
  obtain ⟨γ,hγ⟩ := exists_smoothPairPurityClass N hN i p d 1
  let E := etaleModuleDual F
  let := etaleModuleDualExactPairing F hf
  let := etaleModuleDualExactPairingSwap F hf
  let := ExactPairing.map (I i) E F
  have := dualTensor_preservesFiniteLimits F E
  have := dualTensor_preservesFiniteLimits ((I i).obj F) ((I i).obj E)
  let FZ := (I i).obj F
  let EZ := (I i).obj E
  let TZ := tensorRight EZ
  let TX := tensorRight E
  let pi := (etaleModuleInverseImageAdj.{0,0} R i).tensorRightProjectionIso E F
  let b := extTensorDual FZ EZ FZ 0 (Ext.mk₀ (𝟙 FZ))
  let β := b.mapExactFunctor (D i)
  let a := (Ext.mk₀ (pi.inv.app FZ)).comp β (zero_add 0)
  let σ := (extTensorDual F E ((D i).obj FZ) 2).symm (a.comp γ (zero_add 2))
  refine ⟨σ, fun G q ↦ ?_⟩
  let P := fun y : Ext (TZ.obj G) (unit Z) q ↦ (y.mapExactFunctor (D i)).comp γ rfl
  let v := Ext.mk₀ (pi.inv.app G)
  let cmp := v.precomp (unit X) (zero_add (q+2))
  have hv : Function.Bijective cmp := Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso (pi.inv.app G) _
  have hP : Function.Bijective P := hγ.1 _ q
  let θ := extTensorDual F E ((D i).obj G) (q+2)
  let δ := extTensorDual FZ EZ G q
  have compat (x : Ext G FZ q) :
      θ ((x.mapExactFunctor (D i)).comp σ rfl) = cmp (P (δ x)) := by
    have hx : δ x = (x.mapExactFunctor TZ).comp b (add_zero q) := by
      simpa only [δ,TZ,b,Nat.add_zero,Ext.comp_mk₀_id] using extTensorDual_comp FZ EZ x (Ext.mk₀ (𝟙 FZ))
    have nat : ((x.mapExactFunctor (D i)).mapExactFunctor TX).comp (Ext.mk₀ (pi.inv.app FZ)) (add_zero q) =
        v.comp ((x.mapExactFunctor TZ).mapExactFunctor (D i)) (zero_add q) := by
      simpa only [Ext.comp_mapExactFunctor] using Ext.mapExactFunctor_comp_mk₀_natTransApp x pi.inv
    rw [show θ ((x.mapExactFunctor (D i)).comp σ rfl) = _ from extTensorDual_comp F E _ σ]
    rw [show extTensorDual F E ((D i).obj FZ) 2 σ = _ from AddEquiv.apply_symm_apply _ _, hx]
    change _ = v.comp (((((x.mapExactFunctor TZ).comp b (add_zero q)).mapExactFunctor (D i))).comp γ rfl) (zero_add (q+2))
    rw [Ext.mapExactFunctor_comp]
    exact slide _ _ _ _ _ _ nat
  exact (Function.Bijective.of_comp_iff' θ.bijective _).1
    (show Function.Bijective (fun x : Ext G FZ q ↦ θ ((x.mapExactFunctor (D i)).comp σ rfl)) from
      (funext compat) ▸ (hv.comp (hP.comp δ.bijective)))

/-- The residue-field specialization. -/
theorem exists_smoothDivisorGysinClass {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : EtaleModules.{0,0} (ZMod 2) X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 2) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod 2) E ∧ Module.Finite (ZMod 2) E) F) :
    ∃ σ : Ext ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj ((etaleModuleInverseImage.{0,0} (ZMod 2) i).obj F)) F 2, ∀ (G : EtaleModules.{0,0} (ZMod 2) Z) (q : ℕ),
      Function.Bijective (fun x : Ext G ((etaleModuleInverseImage.{0,0} (ZMod 2) i).obj F) q ↦ (x.mapExactFunctor (etaleModuleDirectImage.{0,0} (ZMod 2) i)).comp σ rfl) :=
  exists_smoothDivisorGysinClassModulus 2 (NeZero.ne (2:Ω)).isUnit i p d F hf

end DimensionGrowth.BettiPhaseGraph.GenericFlag
