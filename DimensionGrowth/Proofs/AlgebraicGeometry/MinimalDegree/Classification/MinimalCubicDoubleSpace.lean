/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularCylinder
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! A divisorial singular locus on an irreducible cubic contains a
codimension-two linear space. In the span of a top component, the cubic
has to vanish if its singular locus has codimension less than three.
An irreducible cubic can contain neither its entire ambient space nor
an entire hyperplane. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m : ℕ}

/-- A divisorial singular component of an irreducible cubic is a double
linear space. The assertion uses the actual cubic, in all ambient dimensions. -/
theorem divisorialCubic_doubleSpace {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (dim : affineDim (singularCone F)=m) :
    ∃ U : Submodule k (Vec k (m+2)), finrank k U=m ∧ (U : Set _)⊆singularCone F := by
  classical
  obtain ⟨S,closed,prime,sing,sd⟩ := cubic_maxSingularComponent F hom
  let U := Submodule.span k S
  have ds : affineDim S=m := sd.trans dim
  have inside : S⊆(U : Set _) := Submodule.subset_span
  have lower : m≤finrank k U := by exact_mod_cast ds.symm.trans_le ((affineDim_mono inside).trans_eq (subspace_affineDim U))
  have upper := U.finrank_le.trans_eq (finrank_fin_fun k)
  obtain ⟨L,J,inv,rangeL,image,full,rank⟩ := spanCoordinates S
  have slice : linearPullback L F=0 := by
    by_contra nonzero
    have bound := (singularSpanning_dimension quadraticIdealOfSpan_bound (homogeneous_linearPullback L hom)
      nonzero (closedCone_preimage L closed) (prime_linear_preimage prime inv image) full
      (fun x hx ↦ singularPullback L (sing hx)) (rank.trans ds)).1
    change m+3≤finrank k U at bound
    omega
  have van (x) (hx : x∈U) : eval x F=0 := by
    obtain ⟨y,rfl⟩ := (rangeL.symm ▸ hx : x∈L.range)
    exact (eval_linearPullback L y F).symm.trans (slice ▸ map_zero _)
  have notFull : finrank k U≠m+2 := by
    intro eq
    have top : U=⊤ := Submodule.eq_top_of_finrank_eq (eq.trans (finrank_fin_fun k).symm)
    exact irr.ne_zero (MvPolynomial.funext (fun x ↦ (van x (top ▸ Submodule.mem_top)).trans (map_zero _).symm))
  have notHyper : finrank k U≠m+1 := by
    intro eq
    obtain ⟨x,hx,nonzero⟩ := irreducibleCubic_properHyperplane F hom irr U eq
    exact nonzero (van x hx)
  have exactRank : finrank k U=m := by omega
  exact ⟨U,exactRank,singularSpan_of_fullDimension sing (ds.trans (congrArg (Nat.cast : ℕ → WithBot ℕ∞) exactRank.symm))⟩

/-- The corresponding original-coordinate equation has two normal
variables and at most three independent quadrics in those variables. -/
theorem divisorialCubic_binaryNormalModel {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (dim : affineDim (singularCone F)=m) :
    ∃ f, ∃ M : NormalForms k 2 f, M.hasModel F ∧ effective F≤f+2 := by
  obtain ⟨U,rank,inside⟩ := divisorialCubic_doubleSpace hom irr dim
  exact singularSpace_normalModel hom U (by omega) inside

end DimensionGrowth
