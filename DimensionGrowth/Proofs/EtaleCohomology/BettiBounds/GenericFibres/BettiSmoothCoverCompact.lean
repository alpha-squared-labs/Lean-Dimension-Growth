/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiSmoothEtaleCoverComponents
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiSmoothAffineBinaryVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleProductCompactificationCohomology
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-! Low compact cohomology of the constant cyclic sheaf on all components
of a finite étale cover of a smooth affine variety. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothEtaleCover_cyclicCompact {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {V U : Scheme.{0}} [IsAffine U] [PreconnectedSpace U] (d : ℕ)
    (p : V ⟶ U) [IsFinite p] [Etale p] (g : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d g]
    (j : CompactificationOf (Over.mk (p ≫ g))) (q : ℕ) (low : q < d) (a : ℕ) :
    Subsingleton (compactCohomology j.immersion
      ((constantSheaf V.smallEtaleTopology (ModuleCat.{0} (ZMod (2^(a+1))))).obj (ModuleCat.of _ (ZMod (2^(a+1))))) q) := by
  let F := smoothAffineCoverComponents d p g
  let R := ZMod (2^(a+1))
  let : Finite F.ι := F.finite
  let h (s : F.ι) := (F.opens s).ι ≫ j.immersion
  let cover := F.compactificationMap h
  let fold := Sigma.desc (fun _ : F.ι ↦ 𝟙 j.space)
  have : IsFinite fold := finiteCoproductMorphism (fun _ ↦ inferInstance)
  have : IsAffine V := isAffine_of_isAffineHom p
  have : Smooth g := SmoothOfRelativeDimension.smooth d g
  have jf : j.immersion ≫ j.toBase = p ≫ g := j.obj.hom.w
  have fac : cover ≫ fold ≫ j.toBase = p ≫ g := by
    let inc := Sigma.desc (fun s : F.ι ↦ (F.opens s).ι)
    have : IsIso inc := F.isIso_coproduct
    apply (cancel_epi inc).mp
    apply Sigma.hom_ext
    intro s
    simp only [inc, Sigma.ι_comp_desc_assoc]
    rw [← Category.assoc, F.compactificationMap_component]
    simp only [Category.assoc, fold, Sigma.ι_comp_desc_assoc, Category.id_comp, h]
    rw [jf]
  let c : CompactificationOf (Over.mk (p ≫ g)) := ⟨StructuredArrow.mk
    (Over.homMk cover fac : Over.mk (p ≫ g) ⟶ Over.mk (fold ≫ j.toBase)),
    inferInstanceAs (IsOpenImmersion cover), inferInstanceAs (IsProper (fold ≫ j.toBase))⟩
  have : IsOpenImmersion c.immersion := c.property.1
  have : ∀ s, IsOpenImmersion (h s) := fun s ↦ inferInstanceAs (IsOpenImmersion ((F.opens s).ι ≫ j.immersion))
  have vanish (s : F.ι) : Subsingleton (compactCohomology (h s)
      ((constantSheaf (F.opens s).toScheme.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of _ R)) q) := by
    have := F.closed s
    have := F.integral s
    let t := (F.opens s).ι ≫ p ≫ g
    have : SmoothOfRelativeDimension d (p ≫ g) := SmoothOfRelativeDimension.etale_comp d p g
    have : SmoothOfRelativeDimension d t := SmoothOfRelativeDimension.etale_comp d _ _
    have : IsAffine (F.opens s).toScheme := isAffine_of_isAffineHom (F.opens s).ι
    have : IsLocallyNoetherian (F.opens s).toScheme := LocallyOfFiniteType.isLocallyNoetherian t
    have : IsNoetherian (F.opens s).toScheme := {}
    have equal : h s ≫ j.toBase = t := by
      change ((F.opens s).ι ≫ j.immersion) ≫ j.toBase = (F.opens s).ι ≫ p ≫ g
      rw [Category.assoc, jf]
    let bMap : Over.mk t ⟶ Over.mk j.toBase := Over.homMk (h s) equal
    let b : CompactificationOf (Over.mk t) := ⟨StructuredArrow.mk bMap,
      inferInstanceAs (IsOpenImmersion (h s)), inferInstanceAs (IsProper j.toBase)⟩
    exact smoothAffineCyclicCompact d t b (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d t).le q low a
  let C (s : F.ι) := compactCohomology (h s)
    ((constantSheaf (F.opens s).toScheme.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of _ R)) q
  let (s : F.ι) : AddCommGroup (C s) := inferInstanceAs (AddCommGroup (Sheaf.H.{0} _ q))
  let e := F.compactificationConstantCohomology h (ModuleCat.of R R) q
  have z : Subsingleton (compactCohomology (F.compactificationMap h)
      ((constantSheaf V.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of _ R)) q) := by
    constructor
    intro x y
    exact (@AddEquiv.toEquiv _ (∀ s, C s) _ _ e).injective
      (funext fun s ↦ (vanish s).allEq _ _)
  obtain ⟨change⟩ := cyclicCompactExt_independent (p ≫ g) j c (2^(a+1)) q
  let c₁ := (fourierStacksConstantCompactEquiv j.immersion R q).trans (fourierStacksConstantCompactExtEquiv j.immersion R q)
  let c₂ := (fourierStacksConstantCompactEquiv c.immersion R q).trans (fourierStacksConstantCompactExtEquiv c.immersion R q)
  exact @Function.Injective.subsingleton _ _ _ ((c₁.trans change).trans c₂.symm).injective z

theorem smoothEtaleCover_binaryCompactExt {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {V U : Scheme.{0}} [IsAffine U] [PreconnectedSpace U] (d : ℕ)
    (p : V ⟶ U) [IsFinite p] [Etale p] (g : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d g]
    (j : CompactificationOf (Over.mk (p ≫ g))) (q : ℕ) (low : q < d) :
    Subsingleton (fourierStacksConstantCompactExt j.immersion (ZMod 2) q) := by
  have h : Subsingleton (compactCohomology j.immersion
      ((constantSheaf V.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of _ (ZMod 2))) q) :=
    smoothEtaleCover_cyclicCompact d p g j q low 0
  exact @Function.Surjective.subsingleton _ _ _ h ((fourierStacksConstantCompactEquiv j.immersion (ZMod 2) q).trans
    (fourierStacksConstantCompactExtEquiv j.immersion (ZMod 2) q)).surjective

end DimensionGrowth.BettiPhaseGraph
