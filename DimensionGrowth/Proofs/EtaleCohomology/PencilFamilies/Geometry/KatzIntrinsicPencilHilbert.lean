/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAmbientFieldExtension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzProjectiveCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilEuler
public import Mathlib.Algebra.Polynomial.Eval.Defs
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilEuler
import all StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic

/-! The integer twist in the Hilbert polynomial computation of Katz, Lemma 9. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance {X : Scheme.{0}} (A : X.Modules) [IsInvertibleModule X A] (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (tensorPowModule X A n) :=
  isInvertibleModule_tensorPowModule X A n

private def cohomologyIso {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    cohomologyOverField k f F n ≅ cohomologyOverField k f G n :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).mapIso
    (((_root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).mapIso e)

private theorem euler_eq_of_moduleIso {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {F G : X.Modules} [F.IsCoherent] [G.IsCoherent] (e : F ≅ G) :
    eulerCharacteristic k f F = eulerCharacteristic k f G := by
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum]
  apply finsum_congr
  intro n
  exact congrArg (fun d : ℕ ↦ (-1 : ℤ) ^ n * (d : ℤ)) (cohomologyIso f e n).toLinearEquiv.finrank_eq

private def pencilTwistIso {X : Scheme.{0}} (A : X.Modules) [IsInvertibleModule X A] (d : ℕ) (n : ℤ) :
    ambientTwist (tensorPowModule X A (n - d)) (natTensorPow A d) ≅ tensorPowModule X A n :=
  tensorPowModuleAddIso X A (n - d) (d : ℤ) ≪≫
    eqToIso (congrArg (tensorPowModule X A) (sub_add_cancel n (d : ℤ)))

/-- The Euler characteristic of the actual restriction of A^n to Z(s). -/
def memberTwistEuler {k : Type} [Field k] {X : Scheme.{0}} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (d : ℕ) (s : (natTensorPow A d).sections) (n : ℤ) : ℤ := by
  let D : X.Modules := natTensorPow A d
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D :=
    isInvertibleModule_natTensorPow A d
  let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := pencilTwist_coherent (tensorPowModule X A n)
  have := isCoherent_pullback i (tensorPowModule X A n)
  exact eulerCharacteristic k (i ≫ f) ((Scheme.Modules.pullback i).obj (tensorPowModule X A n))

/-- For every integer n and degree-d regular section, χ(Z(s),O(n)) = χ(X,O(n)) − χ(X,O(n−d)).
The finite-dimensionality assumptions refer only to the two indicated twists on X. -/
theorem memberTwistEuler_eq_sub {k : Type} [Field k] {X : Scheme.{0}} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (d : ℕ) (s : (natTensorPow A d).sections)
    (seq : @pencilTwistsExact X (natTensorPow A d) (isInvertibleModule_natTensorPow A d) s) (n : ℤ)
    (fin₁ : ∀ j < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f (tensorPowModule X A (n - d)) j))
    (fin₂ : ∀ j < X.affineCoverNum ⊤, FiniteDimensional k (cohomologyOverField k f (tensorPowModule X A n) j)) :
    have := pencilTwist_coherent (tensorPowModule X A (n - d))
    have := pencilTwist_coherent (tensorPowModule X A n)
    memberTwistEuler f A d s n =
      eulerCharacteristic k f (tensorPowModule X A n) - eulerCharacteristic k f (tensorPowModule X A (n - d)) := by
  let D := natTensorPow A d
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D :=
    isInvertibleModule_natTensorPow A d
  let M := tensorPowModule X A (n - d)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    isInvertibleModule_tensorPowModule X A _
  have := pencilTwist_coherent M
  have := pencilTwist_coherent D
  have := pencilTwist_coherent (tensorPowModule X A n)
  have := ambientTwist_coherent M D
  let e := pencilTwistIso A d n
  let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := isCoherent_pullback i (tensorPowModule X A n)
  have := isCoherent_pullback i (ambientTwist M D)
  have h := zeroSchemeTwist_euler_eq_sub f M D s seq fin₁ (fun j hj ↦
    letI := fin₂ j hj
    FiniteDimensional.of_injective (cohomologyIso f e j).toLinearEquiv.toLinearMap
      (cohomologyIso f e j).toLinearEquiv.injective)
  exact (euler_eq_of_moduleIso (i ≫ f) ((Scheme.Modules.pullback i).mapIso e).symm).trans
    (h.trans (congrArg (fun z : ℤ ↦ z - eulerCharacteristic k f M) (euler_eq_of_moduleIso f e)))

/-- If P represents the ambient Hilbert polynomial from twist N onward, the single
polynomial P(T) − P(T−d) represents every member from twist N+d onward. Here
d = 1+m. Both the polynomial and the threshold are independent of the parameter. -/
theorem intrinsicPencil_hilbertPolynomial {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X)
    (P : Polynomial ℚ) (N : ℤ)
    (ambient : ∀ n ≥ N, have := pencilTwist_coherent (tensorPowModule X A n)
      P.eval (n : ℚ) = (eulerCharacteristic k f (tensorPowModule X A n) : ℚ))
    (finite : ∀ n ≥ N, ∀ j < X.affineCoverNum ⊤,
      FiniteDimensional k (cohomologyOverField k f (tensorPowModule X A n) j))
    (t : Γ(X, ⊤)) (n : ℤ) (hn : N + (1 + m : ℕ) ≤ n) :
    (P - P.comp (Polynomial.X - Polynomial.C ((1 + m : ℕ) : ℚ))).eval (n : ℚ) =
      (memberTwistEuler f A (1 + m) (intrinsicPencilMember A m L G H t) n : ℚ) := by
  let d := 1 + m
  have large : N ≤ n := by omega
  have shifted : N ≤ n - (d : ℤ) := by dsimp [d]; omega
  have seq := intrinsicPencil_twists_exact f A ample m L G H t geom pos base
  have h := memberTwistEuler_eq_sub f A d (intrinsicPencilMember A m L G H t) seq n
    (finite _ shifted) (finite _ large)
  calc
    _ = P.eval (n : ℚ) - P.eval ((n - (d : ℤ) : ℤ) : ℚ) := by
      simp [Polynomial.eval_comp, d]
    _ = _ := by rw [ambient _ large, ambient _ shifted]; exact_mod_cast h.symm

/-- Under coherent cohomology finiteness, Stacks 0BEM supplies the ambient polynomial.
Its degree-d finite difference gives the intrinsic fibre Euler characteristic at every integer twist. -/
theorem exists_intrinsicPencilHilbertPolynomial {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X)
    (finite : ∀ F : X.Modules, F.IsCoherent → ∀ j : ℕ, FiniteDimensional k (cohomologyOverField k f F j)) :
    ∃ P : Polynomial ℚ, ∀ (t : Γ(X, ⊤)) (n : ℤ),
      (P - P.comp (Polynomial.X - Polynomial.C ((1 + m : ℕ) : ℚ))).eval (n : ℚ) =
        (memberTwistEuler f A (1 + m) (intrinsicPencilMember A m L G H t) n : ℚ) := by
  obtain ⟨P, hP⟩ := exists_ambientTwistPolynomial f A finite
  refine ⟨P, fun t n ↦ ?_⟩
  exact intrinsicPencil_hilbertPolynomial f A ample m L G H geom pos base P (n - (1 + m : ℕ))
    (fun j _ ↦ hP j) (fun j _ i _ ↦ finite _ (pencilTwist_coherent (tensorPowModule X A j)) i)
    t n (by omega)

/-- The projective hypotheses of Katz, Lemma 9, suffice for the common member polynomial
in every integer degree, by the projective cohomology finiteness theorem. -/
theorem projective_intrinsicPencilHilbertPolynomial {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f) (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    have : IsProper f := isProper_of_isProjectiveMorphism f hf
    ∃ P : Polynomial ℚ, ∀ (t : Γ(X, ⊤)) (n : ℤ),
      (P - P.comp (Polynomial.X - Polynomial.C ((1 + m : ℕ) : ℚ))).eval (n : ℚ) =
        (memberTwistEuler f A (1 + m) (intrinsicPencilMember A m L G H t) n : ℚ) := by
  have := isProper_of_isProjectiveMorphism f hf
  exact exists_intrinsicPencilHilbertPolynomial f A ample m L G H geom pos base (projective_cohomology_finite f hf)

/-- The chosen ambient polynomial computes the Euler characteristic of every regular
member after base change by its degree-d finite difference. -/
theorem geometricMemberHilbertPolynomial_of_ambient {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f) (A : X.Modules) [IsInvertibleModule X A] :
    have : IsProper f := isProper_of_isProjectiveMorphism f hf
    ∀ (P : Polynomial ℚ), (∀ n : ℤ, have := ambientPower_coherent f A n
      P.eval (n : ℚ) = (eulerCharacteristic k f (tensorPowModule X A n) : ℚ)) →
    ∀ (K : Type) [Field K] [Algebra k K],
      let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let Y := pullback f g
      let B := (Scheme.Modules.pullback (pullback.fst f g)).obj A
      let q := pullback.snd f g
      have : IsProper q := isProper_of_isProjectiveMorphism q (hf.baseChange g)
      have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
      ∀ (d : ℕ) (s : (natTensorPow B d).sections),
        @pencilTwistsExact Y (natTensorPow B d) (isInvertibleModule_natTensorPow B d) s → ∀ n : ℤ,
        (P - P.comp (Polynomial.X - Polynomial.C (d : ℚ))).eval (n : ℚ) =
          (memberTwistEuler q B d s n : ℚ) := by
  intro hf' P hP K _ _
  intro g Y B q hq hY d s seq n
  have pol := ambientTwistPolynomial_baseChange (pullback.fst f g) q f (IsPullback.of_hasPullback f g) A P hP
  have e := memberTwistEuler_eq_sub q B d s seq n
    (fun j _ ↦ projective_cohomology_finite q (hf.baseChange g) _ (ambientPower_coherent q B _) j)
    (fun j _ ↦ projective_cohomology_finite q (hf.baseChange g) _ (ambientPower_coherent q B _) j)
  calc
    _ = P.eval (n : ℚ) - P.eval ((n - d : ℤ) : ℚ) := by simp [Polynomial.eval_comp]
    _ = _ := by rw [pol n, pol (n - d)]; exact_mod_cast e.symm

/-- One polynomial over the ground field computes the Euler characteristic on every
regular degree-d member after every field extension, including the generic parameter field. -/
theorem exists_geometricMemberHilbertPolynomial {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f) (A : X.Modules) [IsInvertibleModule X A] :
    ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Algebra k K],
      let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let Y := pullback f g
      let B := (Scheme.Modules.pullback (pullback.fst f g)).obj A
      let q := pullback.snd f g
      have : IsProper q := isProper_of_isProjectiveMorphism q (hf.baseChange g)
      have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
      ∀ (d : ℕ) (s : (natTensorPow B d).sections),
        @pencilTwistsExact Y (natTensorPow B d) (isInvertibleModule_natTensorPow B d) s → ∀ n : ℤ,
        (P - P.comp (Polynomial.X - Polynomial.C (d : ℚ))).eval (n : ℚ) =
          (memberTwistEuler q B d s n : ℚ) := by
  have := isProper_of_isProjectiveMorphism f hf
  obtain ⟨P, hP⟩ := exists_ambientTwistPolynomial f A (projective_cohomology_finite f hf)
  exact ⟨P, geometricMemberHilbertPolynomial_of_ambient f hf A P hP⟩

end DimensionGrowth.Katz
