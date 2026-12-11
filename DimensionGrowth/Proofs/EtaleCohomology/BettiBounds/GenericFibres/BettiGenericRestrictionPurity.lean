/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionTwist
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionIntegralClass
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-! Cohomological purity for the actual finite locally constant coefficient
sheaf on a smooth geometric divisor. The support group with every test
sheaf identifies, with the shift by two, with its restriction to the
divisor. The comparison tensors the test object with the dual local
system before applying purity with constant coefficients. -/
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

private def modulusUnitIso (N : ℕ) (Y : Scheme.{0}) : unitSheaf (X := Y) N ≅ 𝟙_ (EtaleModules.{0,0} (ZMod N) Y) := by
  let := isMonoidal_W_smallEtale_module.{0,0} (ZMod N) Y
  let T := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{1} (ZMod N))
  exact (Functor.Monoidal.εIso T).symm

/-- A coefficient sheaf with a dual yields an exact tensor functor over any modulus. -/
theorem dualTensor_preservesFiniteLimits {Y : Scheme.{0}} (F E : M Y) [h : ExactPairing E F] :
    PreservesFiniteLimits (tensorRight E) :=
  (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_exactPairing E F h
    (BraidedCategory.exactPairing_swap E F)).2.1

def extTensorDual {Y : Scheme.{0}} (F E : M Y) [ExactPairing E F] (G : M Y) (q : ℕ) :
    Ext G F q ≃+ Ext (G ⊗ E) (unit Y) q := by
  let t := tensorRight F
  let s := tensorRight E
  have hs := dualTensor_preservesFiniteLimits F E
  letI := BraidedCategory.exactPairing_swap E F
  have ht := dualTensor_preservesFiniteLimits E F
  let e : (unit Y) ⊗ F ≅ F := t.mapIso (modulusUnitIso N Y) ≪≫ λ_ F
  let a := AddEquiv.ofBijective ((Ext.mk₀ e.inv).postcomp G (add_zero q))
    (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso e.inv q)
  let adj := tensorRightAdjunction E F
  let b := AddEquiv.ofBijective (Stacks.ExtAdjunction.extMap adj G (unit Y) q)
    (Stacks.ExtAdjunction.extMap_bijective adj G (unit Y) q)
  exact a.trans b

/-- The tensor-dual adjunction also intertwines Yoneda composition with
every extension of the first variable. -/
theorem extTensorDual_comp {Y : Scheme.{0}} (F E : M Y) [ExactPairing E F]
    [PreservesFiniteLimits (tensorRight E)] {A B : M Y}
    {u v : ℕ} (x : Ext A B u) (y : Ext B F v) :
    extTensorDual F E A (u+v) (x.comp y rfl) =
      (x.mapExactFunctor (tensorRight E)).comp (extTensorDual F E B v y) rfl := by
  let e : (unit Y) ⊗ F ≅ F := (tensorRight F).mapIso (modulusUnitIso N Y) ≪≫ λ_ F
  let adj := tensorRightAdjunction E F
  change (((x.comp y rfl).comp (Ext.mk₀ e.inv) (add_zero _)).mapExactFunctor (tensorRight E)).comp
      (Ext.mk₀ (adj.counit.app (unit Y))) (add_zero _) =
    (x.mapExactFunctor (tensorRight E)).comp
      (((y.comp (Ext.mk₀ e.inv) (add_zero _)).mapExactFunctor (tensorRight E)).comp
        (Ext.mk₀ (adj.counit.app (unit Y))) (add_zero _)) rfl
  simp only [Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero]

variable (N) in
/-- Purity with supports and lisse coefficients on a smooth divisor:
`Ext_X^(q+2)(i_* G,F) ≅ Ext_Z^q(G,i^*F)` for all test sheaves `G`,
and the two groups with supports in degrees below two vanish. -/
theorem smoothDivisor_purityWithCoefficientsModulus {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hN : IsUnit (N:Ω))
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : M X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith R X.smallEtaleTopology
      (fun E ↦ Module.Free R E ∧ Module.Finite R E) F) (G : M Z) :
    (∀ q : ℕ, Nonempty (Ext G ((I i).obj F) q ≃+ Ext ((D i).obj G) F (q+2))) ∧
    ∀ q : ℕ, q < 2 → Subsingleton (Ext ((D i).obj G) F q) := by
  obtain ⟨γ,hγ⟩ := exists_smoothPairPurityClass N hN i p d 1
  let E := etaleModuleDual F
  let := etaleModuleDualExactPairing F hf
  let := etaleModuleDualExactPairingSwap F hf
  let := ExactPairing.map (I i) E F
  let G' := G ⊗ (I i).obj E
  let pi := ((etaleModuleInverseImageAdj.{0,0} R i).tensorRightProjectionIso E F).app G
  let cmp (q : ℕ) := AddEquiv.ofBijective ((Ext.mk₀ pi.inv).precomp (unit X) (zero_add q))
    (Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso pi.inv q)
  let target (q : ℕ) := (cmp q).trans (extTensorDual F E ((D i).obj G) q).symm
  constructor
  · intro q
    let m := (γ.postcomp ((D i).obj G') rfl).comp ((D i).mapExtAddHom G' (unit Z) q)
    let P := AddEquiv.ofBijective m (hγ.1 G' q)
    exact ⟨(extTensorDual ((I i).obj F) ((I i).obj E) G q).trans (P.trans (target (q+2)))⟩
  · intro q hq
    have : Subsingleton (Ext ((tensorRight ((I i).obj E) ⋙ (D i)).obj G) (unit X) q) := hγ.2 G' q hq
    exact (target q).surjective.subsingleton

/-- Purity with supports and lisse coefficients on a smooth divisor:
`Ext_X^(q+2)(i_* G,F) ≅ Ext_Z^q(G,i^*F)` for all test sheaves `G`,
and the two groups with supports in degrees below two vanish. -/
theorem smoothDivisor_purityWithCoefficients {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : EtaleModules.{0,0} (ZMod 2) X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 2) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod 2) E ∧ Module.Finite (ZMod 2) E) F) (G : EtaleModules.{0,0} (ZMod 2) Z) :
    (∀ q : ℕ, Nonempty (Ext G ((etaleModuleInverseImage.{0,0} (ZMod 2) i).obj F) q ≃+ Ext ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj G) F (q+2))) ∧
    ∀ q : ℕ, q < 2 → Subsingleton (Ext ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj G) F q) :=
  smoothDivisor_purityWithCoefficientsModulus 2 (NeZero.ne (2:Ω)).isUnit i p d F hf G

end DimensionGrowth.BettiPhaseGraph.GenericFlag
