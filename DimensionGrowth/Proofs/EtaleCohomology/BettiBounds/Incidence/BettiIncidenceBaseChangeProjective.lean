/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Quotient
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! Projective incidence on the dual chart where the first coefficient is
one. Solving for the first spatial coordinate identifies the incidence
globally with the projective space of the remaining spatial coordinates over
the coefficient ring. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open MvPolynomial Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjPolyChart

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {m : ℕ}

/-- The eliminated first homogeneous coordinate of the hyperplane. -/
def linearIntercept (u : Fin m → R) : MvPolynomial (Fin m) R :=
  -∑ j, C (u j) * X j

theorem linearIntercept_homogeneous (u : Fin m → R) : (linearIntercept u).IsHomogeneous 1 := by
  exact ((homogeneousSubmodule (Fin m) R 1).sum_mem (fun j _ => isHomogeneous_C_mul_X _ _)).neg

/-- Pullback of homogeneous coordinates to a hyperplane with first
coefficient one. Its graded map is valid over an arbitrary coefficient ring. -/
def projectiveIncidenceGraded (u : Fin m → R) :
    homogeneousSubmodule (Fin (m+1)) R →+*ᵍ homogeneousSubmodule (Fin m) R where
  toRingHom := (aeval (R := R) (Fin.cons (α := fun _ => MvPolynomial (Fin m) R) (linearIntercept u) MvPolynomial.X)).toRingHom
  map_mem {t p} hp := by
    change (aeval (R := R) (Fin.cons (α := fun _ => MvPolynomial (Fin m) R) (linearIntercept u) MvPolynomial.X) p).IsHomogeneous t
    have h : ∀ j, ((Fin.cons (α := fun _ => MvPolynomial (Fin m) R) (linearIntercept u) MvPolynomial.X) j).IsHomogeneous 1 :=
      Fin.forall_fin_succ.mpr ⟨linearIntercept_homogeneous u, fun j => isHomogeneous_X R j⟩
    simpa only [one_mul] using (show p.IsHomogeneous t from hp).aeval _ h

theorem projectiveIncidenceGraded_surjective (u : Fin m → R) :
    Function.Surjective (projectiveIncidenceGraded u) := by
  have h : (aeval (R := R) (Fin.cons (α := fun _ => MvPolynomial (Fin m) R) (linearIntercept u) MvPolynomial.X)).comp (rename Fin.succ) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact fun p => ⟨rename Fin.succ p, DFunLike.congr_fun h p⟩

/-- Global closed immersion of the normalized hyperplane over the coefficient ring. -/
def projectiveIncidence (u : Fin m → R) : AlgebraicGeometry.Proj (homogeneousSubmodule (Fin m) R) ⟶
    AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (m+1)) R) :=
  Proj.map (projectiveIncidenceGraded u) (Proj.irrelevant_le_map_of_surjective _
    (projectiveIncidenceGraded_surjective u))

instance (u : Fin m → R) : IsClosedImmersion (projectiveIncidence u) :=
  Proj.isClosedImmersion_map_of_surjective (f := projectiveIncidenceGraded u) _
    (projectiveIncidenceGraded_surjective u)

/-- The kernel defining the projective incidence is the single homogeneous
linear equation, including its scheme structure. -/
theorem projectiveIncidenceGraded_kernel (u : Fin m → R) :
    RingHom.ker (projectiveIncidenceGraded u).toRingHom =
      Ideal.span {X 0 - rename Fin.succ (linearIntercept u)} := by
  let E := MvPolynomial.finSuccEquiv R m
  have eval : (Polynomial.evalRingHom (linearIntercept u)).comp E.toRingHom =
      (projectiveIncidenceGraded u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [E, MvPolynomial.finSuccEquiv_apply, projectiveIncidenceGraded]
    · intro j
      cases j using Fin.cases <;> simp [E, projectiveIncidenceGraded, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_succ]
  have tail : (E.toRingHom.comp (rename (R := R) Fin.succ).toRingHom) = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [E, MvPolynomial.finSuccEquiv_apply]
    · intro j
      simp [E, MvPolynomial.finSuccEquiv_X_succ]
  have gen : E (X 0 - rename Fin.succ (linearIntercept u)) =
      Polynomial.X - Polynomial.C (linearIntercept u) := by
    rw [map_sub, show E (X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
      show E (rename Fin.succ (linearIntercept u)) = _ from DFunLike.congr_fun tail _]
  rw [← eval]
  change (RingHom.ker (Polynomial.evalRingHom (linearIntercept u))).comap E.toRingHom = _
  rw [Polynomial.ker_evalRingHom, ← gen]
  have he := Ideal.map_span E.toRingHom {X 0 - rename Fin.succ (linearIntercept u)}
  rw [Set.image_singleton] at he
  exact (congrArg (Ideal.comap E.toRingHom) he.symm).trans
    (Ideal.comap_map_of_bijective E.toRingHom E.bijective)

/-- The projection forgetting the coefficients in the ambient projective
space on the normalized affine dual chart is smooth. -/
theorem projectiveAmbientProjection_smooth (k : Type) [CommRing k] (n d : ℕ) :
    Smooth (projModelMap n (C : k →+* MvPolynomial (Fin d) k)) := by
  have : Smooth (Spec.map (CommRingCat.ofHom (C : k →+* MvPolynomial (Fin d) k))) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    exact RingHom.smooth_algebraMap.mpr inferInstance
  exact MorphismProperty.of_isPullback (isPullback_projModelToSpec k (MvPolynomial (Fin d) k) n C) this

end DimensionGrowth.BettiIncidenceBaseChange
