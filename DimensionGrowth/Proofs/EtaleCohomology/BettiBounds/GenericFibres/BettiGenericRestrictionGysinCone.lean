/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionPurityClass
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.HomologicalDualityExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ExtOfComplementDirectImage

/-! The cone of the actual Gysin class of a smooth divisor is right
orthogonal to the closed part, including in negative cohomological degrees. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open Stacks.EtaleCohomology Stacks.TopTruncationExt Stacks.HomologicalDuality
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
universe w
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

private theorem bijective_postcomp_shift_of_ext {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{w} C] (P A F : C) (σ : Ext.{w} A F 2)
    (hp : ∀ q : ℕ, Function.Bijective (fun y : Ext.{w} P A q ↦ y.comp σ rfl))
    (hn : ∀ q : ℕ, q < 2 → Subsingleton (Ext.{w} P F q)) (n : ℤ) :
    Function.Bijective (fun y : (S).obj P ⟶ ((S).obj A)⟦n⟧ ↦ y ≫ (extPlus σ)⟦n⟧') := by
  by_cases h : 0 ≤ n
  · lift n to ℕ using h
    let a := (shiftFunctorAdd' (DerivedCategory.Plus C) 2 (n:ℤ) ((n+2:ℕ):ℤ) (by omega)).symm.app ((S).obj F)
    let b := Iso.homCongr (Iso.refl ((S).obj P)) a
    apply (Function.Bijective.of_comp_iff' b.bijective _).1
    apply (Function.Bijective.of_comp_iff _ (extPlus_bijective.{w} P A n)).1
    have z (x : Ext.{w} P A n) : b (extPlus x ≫ (extPlus σ)⟦(n:ℤ)⟧') = extPlus (x.comp σ rfl) := by
      rw [extPlus_comp]
      simp [b, a, ShiftedHom.comp, Iso.homCongr]
    change Function.Bijective (fun x : Ext.{w} P A n ↦ b (extPlus x ≫ (extPlus σ)⟦(n:ℤ)⟧'))
    simp_rw [z]
    exact (extPlus_bijective.{w} P F (n+2)).comp (hp n)
  · let a := (shiftFunctorAdd' (DerivedCategory.Plus C) 2 n (2+n) rfl).symm.app ((S).obj F)
    let b := Iso.homCongr (Iso.refl ((S).obj P)) a
    apply (Function.Bijective.of_comp_iff' b.bijective _).1
    have s := subsingleton_hom_single_shift_of_neg P A (lt_of_not_ge h)
    have t : Subsingleton ((S).obj P ⟶ ((S).obj F)⟦2+n⟧) := by
      by_cases hn' : 0 ≤ 2+n
      · let k := (2+n).toNat
        have hk : (k:ℤ) = 2+n := Int.toNat_of_nonneg hn'
        rw [←hk]
        have := hn k (by dsimp [k]; omega)
        exact (extPlus_bijective.{w} P F k).surjective.subsingleton
      · exact subsingleton_hom_single_shift_of_neg P F (lt_of_not_ge hn')
    exact ⟨fun _ _ _ ↦ s.elim _ _, fun _ ↦ ⟨0, t.elim _ _⟩⟩

/-- If all shifts of the first arrow are bijective on morphisms from a fixed object,
then no shift of its cone admits a nonzero morphism from that object. -/
theorem subsingleton_shifted_cone_of_bijective {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (W : C) (T : Triangle C) (hT : T ∈ distTriang C)
    (h : ∀ q : ℤ, Function.Bijective (fun f : W ⟶ T.obj₁⟦q⟧ ↦ f ≫ T.mor₁⟦q⟧')) (n : ℤ) :
    Subsingleton (W ⟶ T.obj₃⟦n⟧) := by
  let adj := (shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction
  let move {A B : C} (f : A ⟶ B) (hb : Function.Bijective
      (fun t : W ⟶ A⟦n⟧ ↦ t ≫ f⟦n⟧')) :
      Function.Bijective (fun t : W⟦-n⟧ ⟶ A ↦ t ≫ f) := by
    apply (Function.Bijective.of_comp_iff' (adj.homEquiv W B).bijective _).1
    change Function.Bijective (fun t : W⟦-n⟧ ⟶ A ↦ adj.homEquiv W B (t ≫ f))
    simp_rw [adj.homEquiv_naturality_right]
    exact hb.comp (adj.homEquiv W A).bijective
  have hnext : Function.Injective (fun t : W ⟶ T.obj₁⟦(1:ℤ)⟧⟦n⟧ ↦ t ≫ T.mor₁⟦(1:ℤ)⟧'⟦n⟧') := by
    intro x y eq
    let e := shiftFunctorAdd' C 1 n (n+1) (by omega)
    apply (cancel_mono (e.inv.app T.obj₁)).1
    apply (h (n+1)).1
    change (x ≫ e.inv.app _) ≫ _ = (y ≫ e.inv.app _) ≫ _
    rw [Category.assoc, Category.assoc, ← e.inv.naturality]
    simpa only [Functor.comp_map, ←Category.assoc] using congrArg (· ≫ e.inv.app T.obj₂) eq
  have next' : Function.Injective (fun t : W⟦-n⟧ ⟶ T.obj₁⟦(1:ℤ)⟧ ↦ t ≫ T.mor₁⟦(1:ℤ)⟧') := by
    intro x y eq
    apply (adj.homEquiv W _).injective
    apply hnext
    exact (adj.homEquiv_naturality_right x (T.mor₁⟦(1:ℤ)⟧')).symm.trans
      ((congrArg (adj.homEquiv W _) eq).trans (adj.homEquiv_naturality_right y (T.mor₁⟦(1:ℤ)⟧')))
  have hz (f : W⟦-n⟧ ⟶ T.obj₃) : f = 0 := by
    have h₃ : f ≫ T.mor₃ = 0 := next' (by
      change (f ≫ T.mor₃) ≫ T.mor₁⟦(1:ℤ)⟧' = 0 ≫ _
      rw [Category.assoc, comp_distTriang_mor_zero₃₁ T hT, Limits.comp_zero, Limits.zero_comp])
    obtain ⟨g,hg⟩ := T.coyoneda_exact₃ hT f h₃
    obtain ⟨w,hw⟩ := (move T.mor₁ (h n)).2 g
    rw [hg, ←hw, Category.assoc, comp_distTriang_mor_zero₁₂ T hT, Limits.comp_zero]
  exact (adj.homEquiv W T.obj₃).subsingleton_congr.mp ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

variable {N : ℕ}
local notation "R" => ZMod N
local notation "M" Y:arg => EtaleModules.{0,0} R Y
local notation "I" f:arg => etaleModuleInverseImage.{0,0} R f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} R f

variable (N) in
/-- In a smooth closed pair the cone of the Gysin morphism receives no
nonzero morphism from any shifted closed sheaf. -/
theorem exists_smoothDivisorGysinConeModulus {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hN : IsUnit (N:Ω))
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : M X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith R X.smallEtaleTopology
      (fun E ↦ Module.Free R E ∧ Module.Finite R E) F) :
    ∃ σ : Ext ((D i).obj ((I i).obj F)) F 2, ∀ (K : DerivedCategory.Plus (M X))
      (u : ((S).obj F)⟦(2:ℤ)⟧ ⟶ K) (v : K ⟶ ((S).obj ((D i).obj ((I i).obj F)))⟦(1:ℤ)⟧),
      Triangle.mk (extPlus σ) u v ∈ distTriang _ → ∀ (G : M Z) (n : ℤ),
        Subsingleton ((S).obj ((D i).obj G) ⟶ K⟦n⟧) := by
  obtain ⟨σ,hσ⟩ := exists_smoothDivisorGysinClassModulus N hN i p d F hf
  refine ⟨σ, fun K u v hT G n ↦ ?_⟩
  apply subsingleton_shifted_cone_of_bijective _ (Triangle.mk (extPlus σ) u v) hT _ n
  intro q
  apply bijective_postcomp_shift_of_ext ((D i).obj G) ((D i).obj ((I i).obj F)) F σ _ _ q
  · intro m
    exact (Function.Bijective.of_comp_iff _
      (bijective_mapExtAddHom_etaleModuleDirectImage_closedImmersion R i G ((I i).obj F) m)).1 (hσ G m)
  · exact (smoothDivisor_purityWithCoefficientsModulus N hN i p d F hf G).2

/-- The residue-field specialization. -/
theorem exists_smoothDivisorGysinCone {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of Ω))
    (d : ℕ) [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : EtaleModules.{0,0} (ZMod 2) X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 2) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod 2) E ∧ Module.Finite (ZMod 2) E) F) :
    ∃ σ : Ext ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj ((etaleModuleInverseImage.{0,0} (ZMod 2) i).obj F)) F 2, ∀ (K : DerivedCategory.Plus (EtaleModules.{0,0} (ZMod 2) X))
      (u : ((S).obj F)⟦(2:ℤ)⟧ ⟶ K) (v : K ⟶ ((S).obj ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj ((etaleModuleInverseImage.{0,0} (ZMod 2) i).obj F)))⟦(1:ℤ)⟧),
      Triangle.mk (extPlus σ) u v ∈ distTriang _ → ∀ (G : EtaleModules.{0,0} (ZMod 2) Z) (n : ℤ),
        Subsingleton ((S).obj ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj G) ⟶ K⟦n⟧) :=
  exists_smoothDivisorGysinConeModulus 2 (NeZero.ne (2:Ω)).isUnit i p d F hf

end DimensionGrowth.BettiPhaseGraph.GenericFlag
