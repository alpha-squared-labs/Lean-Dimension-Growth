/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilSequence
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilSequence
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
public import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverNumber
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence
import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.ProperVanishing
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced

/-! The Euler characteristic of a twisted pencil member in Katz, Lemma 9, pp. 883–884.
Finiteness of cohomology is used only for the two fixed ambient twists. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Additivity for the quotient from finiteness on the two fixed terms.
Finiteness on the varying quotient follows from the connecting map. -/
theorem euler_quotient_eq_sub {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] {S : ShortComplex X.Modules}
    (exact : S.ShortExact) [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    (fin₁ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (fin₂ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f S.X₂ n)) :
    eulerCharacteristic k f S.X₃ = eulerCharacteristic k f S.X₂ - eulerCharacteristic k f S.X₁ := by
  have : S.X₁.IsQuasicoherent := isQuasicoherent_of_isCoherent S.X₁
  obtain ⟨δ, _, _, bc, _⟩ := exists_cohomologyOverField_longExactSequence k f exact
  apply eq_sub_of_add_eq'
  apply (eulerCharacteristic_add_of_shortExact_of_finiteDimensional' k f exact fin₁ _).symm
  intro n hn
  have := fin₂ n hn
  have : FiniteDimensional k (cohomologyOverField k f S.X₁ (n + 1)) := by
    by_cases low : n + 1 < X.affineCoverNum ⊤
    · exact fin₁ _ low
    · exact finiteDimensional_of_isZero k
        (isZero_cohomologyOverField_of_affineCoverNum_le k f S.X₁ _ (le_of_not_gt low))
  exact Module.finiteDimensional_of_exact (cohomologyOverFieldMap k f S.g n).hom (δ n).hom (bc n)

/-- The middle term M ⊗ D of the twisted fibre sequence. -/
def ambientTwist {X : Scheme.{0}} (M D : X.Modules) : X.Modules := by
  letI : MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
  exact M ⊗ D

/-- The twist on the zero scheme, pushed to the ambient scheme. -/
def fibreTwist {X : Scheme.{0}} (M D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D] (s : D.sections) : X.Modules :=
  let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
  (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj (ambientTwist M D))

/-- Invertible twists on the locally Noetherian ambient scheme are coherent. -/
theorem pencilTwist_coherent {X : Scheme.{0}} [IsLocallyNoetherian X] (M : X.Modules)
    [h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    M.IsCoherent := by
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X M

theorem ambientTwist_coherent {X : Scheme.{0}} (M D : X.Modules)
    [M.IsCoherent] [D.IsCoherent] : (ambientTwist M D).IsCoherent :=
  AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace M D

/-- A regular member has coherent direct image, by taking the cokernel in the fibre sequence. -/
theorem fibreTwist_coherent {X : Scheme.{0}} [IsLocallyNoetherian X] (M D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : D.sections) (seq : pencilTwistsExact D s) : (fibreTwist M D s).IsCoherent := by
  have := pencilTwist_coherent M
  have := pencilTwist_coherent D
  have := ambientTwist_coherent M D
  obtain ⟨h, exact⟩ := seq M
  let S := ShortComplex.mk _ _ h
  have c₁ : S.X₁.IsCoherent := ‹M.IsCoherent›
  have c₂ : S.X₂.IsCoherent := ‹(ambientTwist M D).IsCoherent›
  have := _root_.SheafOfModules.cokernel_isCoherent S.f
  let e : S.X₃ ≅ cokernel S.f := exact.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e

/-- The intrinsic fibre has the same ambient Euler-characteristic
difference for every regular member, at each fixed twist. -/
theorem fibreTwist_euler_eq_sub {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (M D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : D.sections) (seq : pencilTwistsExact D s) [M.IsCoherent]
    [(ambientTwist M D).IsCoherent] [(fibreTwist M D s).IsCoherent]
    (fin₁ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f M n))
    (fin₂ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f (ambientTwist M D) n)) :
    eulerCharacteristic k f (fibreTwist M D s) =
      eulerCharacteristic k f (ambientTwist M D) - eulerCharacteristic k f M := by
  obtain ⟨h, exact⟩ := seq M
  exact @euler_quotient_eq_sub k _ X f _ (ShortComplex.mk _ _ h) exact
    ‹M.IsCoherent› ‹(ambientTwist M D).IsCoherent› ‹(fibreTwist M D s).IsCoherent› fin₁ fin₂

/-- Euler characteristic of the restricted twist on the member scheme. -/
def zeroSchemeTwistEuler {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [IsLocallyNoetherian X] (M D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : D.sections) : ℤ :=
    let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
    have := pencilTwist_coherent M
    have := pencilTwist_coherent D
    have := ambientTwist_coherent M D
    have := LocallyOfFiniteType.isLocallyNoetherian i
    have := isCoherent_pullback i (ambientTwist M D)
    eulerCharacteristic k (i ≫ f) ((Scheme.Modules.pullback i).obj (ambientTwist M D))

/-- Compute the Euler characteristic on the zero scheme itself. Restriction of scalars
in the closed-immersion comparison preserves the action of the original base field. -/
theorem zeroSchemeTwist_euler_eq_sub {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [IsLocallyNoetherian X] (M D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : D.sections) (seq : pencilTwistsExact D s)
    (fin₁ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f M n))
    (fin₂ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f (ambientTwist M D) n)) :
    have := pencilTwist_coherent M
    have := pencilTwist_coherent D
    have := ambientTwist_coherent M D
    zeroSchemeTwistEuler f M D s =
      eulerCharacteristic k f (ambientTwist M D) - eulerCharacteristic k f M := by
  unfold zeroSchemeTwistEuler
  let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
  have := pencilTwist_coherent M
  have := pencilTwist_coherent D
  have := ambientTwist_coherent M D
  have := fibreTwist_coherent M D s seq
  have := LocallyOfFiniteType.isLocallyNoetherian i
  let G := (Scheme.Modules.pullback i).obj (ambientTwist M D)
  have : G.IsCoherent := isCoherent_pullback i _
  apply Eq.trans _ (fibreTwist_euler_eq_sub f M D s seq fin₁ fin₂)
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum]
  apply finsum_congr
  intro n
  exact congrArg (fun d : ℕ ↦ (-1 : ℤ) ^ n * (d : ℤ))
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f G n).toLinearEquiv.finrank_eq

open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-- In Katz's two geometric cases the twisted Euler characteristic on the member scheme
is independent of the pencil parameter. The finiteness inputs concern only X. -/
theorem intrinsicPencil_euler_independent {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤)) (t u : Γ(X, ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X)
    (M : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (fin₁ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f M n))
    (fin₂ : ∀ n < X.affineCoverNum ⊤, FiniteDimensional k
      (cohomologyOverField k f (ambientTwist M (natTensorPow A (1 + m))) n)) :
    @zeroSchemeTwistEuler k _ X f _ _ M _ (isInvertibleModule_natTensorPow A (1 + m)) _
      (intrinsicPencilMember A m L G H t) =
      @zeroSchemeTwistEuler k _ X f _ _ M _ (isInvertibleModule_natTensorPow A (1 + m)) _
      (intrinsicPencilMember A m L G H u) := by
  have equal (v) := @zeroSchemeTwist_euler_eq_sub k _ X f _ _ M _
    (isInvertibleModule_natTensorPow A (1 + m)) _ (intrinsicPencilMember A m L G H v)
    (intrinsicPencil_twists_exact f A ample m L G H v geom pos base) fin₁ fin₂
  exact (equal t).trans (equal u).symm

end DimensionGrowth.Katz
