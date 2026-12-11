/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionTorsor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ExtOfComplementDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-! Global cohomological purity for smooth pairs over an algebraically
closed field with arbitrary invertible finite cyclic coefficients. The
local purity and gluing theorems use the modulus itself. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity
open Stacks.EtaleCohomology.Purity.Gysin
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "D" n:arg i:arg => etaleModuleDirectImage.{0,0} (ZMod n) i
local notation "unit" n:arg Y:arg => unitSheaf (X := Y) n
/-- The Yoneda class is simultaneously a support isomorphism in every
degree, for each modulus invertible in the geometric base field. -/
theorem exists_smoothPairPurityClass (N : ℕ) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (hN : IsUnit (N:Ω)) {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (.of Ω)) (d c : ℕ) [SmoothOfRelativeDimension (d+c) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z] :
    ∃ γ : Ext ((D N i).obj (unit N Z)) (unit N X) (2*c),
      (∀ (G : EtaleModules.{0,0} (ZMod N) Z) (q : ℕ), Function.Bijective
        (fun y : Ext G (unit N Z) q ↦ (y.mapExactFunctor (D N i)).comp γ rfl)) ∧
      (∀ (G : EtaleModules.{0,0} (ZMod N) Z) (q : ℕ), q < 2*c →
        Subsingleton (Ext ((D N i).obj G) (unit N X) q)) := by
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  have : Smooth (i ≫ p) := SmoothOfRelativeDimension.smooth d (i ≫ p)
  let P := D N i
  have hlocal (x : Z) : ∃ O : Z.Opens, x ∈ O ∧ IsPreirreducible (O : Set Z) ∧
      ∃ a : Ext (P.obj (localUnit (N := N) O)) (unit N X) (2*c), IsLocalPurityClass i O a := by
    obtain ⟨U,hU,γ,hγ⟩ := localPurityFun Ω N hN X Z p i d c x
    obtain ⟨a,ha⟩ := exists_isLocalPurityClass_of_isPurityClassFun i U γ hγ
    obtain ⟨V,hV,hx,hirr⟩ := exists_isOpen_isIrreducible_of_smooth (i ≫ p) x
    let O := i ⁻¹ᵁ U ⊓ ⟨V,hV⟩
    exact ⟨O, ⟨hU,hx⟩, hirr.2.open_subset O.isOpen (fun _ hy ↦ hy.2),
      _,ha.restrict i inf_le_left⟩
  choose O hx hO ha using hlocal
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (O x : Set Z))
    (fun x ↦ (O x).isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x,hx x⟩)
  obtain ⟨b,hb⟩ := exists_isLocalPurityClass_finset_sup i O hO ha s
  let W := s.sup O
  have hW (x : Z) : x ∈ W := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact (Finset.le_sup hy : O y ≤ s.sup O) hxy
  let ε := (etaleModuleExtensionByZeroAdj.{0,0} (ZMod N) W.ι).counit
  have hε (F : EtaleModules.{0,0} (ZMod N) Z) : IsIso (ε.app F) :=
    isIso_counit_extensionByZeroAdj_of_forall_mem (N := N) W hW F
  let e := asIso (ε.app (unit N Z))
  let γ := (Ext.mk₀ (P.map e.inv)).comp b (zero_add _)
  have good (G : EtaleModules.{0,0} (ZMod N) Z) : IsGoodAt P γ G := by
    apply (isGoodAt_comp_mk₀_iff P b e.inv G (fun q ↦
      Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso (X := _) _ q)).2
    exact (hb ((etaleModuleRestriction.{0,0} (ZMod N) W.ι).obj G)).of_iso _ _ (asIso (ε.app G))
  exact ⟨γ, (fun G q ↦ (good G).1 q _ rfl), fun G ↦ (good G).2⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
