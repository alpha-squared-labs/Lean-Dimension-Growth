/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreBinaryFibres
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Rational directions of the binary zero level. Distinct directions
are disjoint after removing the origin, also for a repeated binary root. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroCentreRays (Q : Fin N → Poly k 2) : Finset (Point k 2) :=
  ({p : Point k 2 | ∀ i, eval p.rep (Q i)=0} : Set (Point k 2)).toFinite.toFinset

@[simp] theorem quadricZeroCentre_mem_rays (Q : Fin N → Poly k 2) (p : Point k 2) :
    p ∈ quadricZeroCentreRays Q ↔ ∀ i, eval p.rep (Q i)=0 := Set.Finite.mem_toFinset _

theorem quadricZeroCentre_rays_card (Q : Fin N → Poly k 2) (quad : ∀ i, (Q i).IsHomogeneous 2)
    (nz : ∃ i, Q i≠0) : (quadricZeroCentreRays Q).card ≤ 2 := by
  classical
  obtain ⟨j,hj⟩ := nz
  obtain ⟨fin,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) (quad j) hj (by decide))
  rw [idealPoints_span_form] at fin cap
  have sub : (↑(quadricZeroCentreRays Q) : Set (Point k 2)) ⊆ hypersurface (Q j) :=
    fun p hp ↦ (quadricZeroCentre_mem_rays Q p).mp hp j
  simpa using (Set.ncard_le_ncard sub fin).trans cap

open scoped Classical in
/-- Decompose a finite sum over all binary zeros into its origin and
the punctured rational projective rays, with arbitrary complex weights. -/
theorem quadricZeroCentre_zeroFibre_rays (Q : Fin N → Poly k 2) (quad : ∀ i, (Q i).IsHomogeneous 2)
    (f : Vec k 2 → ℂ) :
    (∑ z ∈ Finset.univ.filter (fun z : Vec k 2 ↦ ∀ i, eval z (Q i)=0), f z) =
      f 0+∑ p ∈ quadricZeroCentreRays Q, ∑ a ∈ Finset.univ.erase (0:k), f (a • p.rep) := by
  classical
  let D := quadricZeroCentreRays Q
  let S := Finset.univ.filter (fun z : Vec k 2 ↦ ∀ i, eval z (Q i)=0)
  have zS : (0 : Vec k 2) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i ↦ by
    rw [eval_zero]; exact (quad i).coeff_eq_zero (d:=0) (by simp)⟩
  change ∑ z ∈ S, f z=f 0+_
  rw [←Finset.add_sum_erase S f zS]
  congr 1
  rw [Finset.sum_sigma' D (fun _ ↦ Finset.univ.erase (0:k))]
  symm
  let val (c : (p : Point k 2) × k) := c.2 • c.1.rep
  have pos (c : (p : Point k 2) × k) (hc : c ∈ D.sigma (fun _ ↦ Finset.univ.erase (0:k))) : c.2≠0 :=
    (Finset.mem_erase.mp (Finset.mem_sigma.mp hc).2).1
  have mk (p : Point k 2) (a : k) (na : a≠0) : Projectivization.mk k (a • p.rep)
      (smul_ne_zero na p.rep_ne_zero)=p :=
    ((Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨a,rfl⟩).trans p.mk_rep
  apply Finset.sum_bij (fun c _ ↦ val c)
  · intro c hc
    have prop := (quadricZeroCentre_mem_rays Q c.1).mp (Finset.mem_sigma.mp hc).1
    refine Finset.mem_erase.mpr ⟨smul_ne_zero (pos c hc) c.1.rep_ne_zero,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro i
    change eval (c.2 • c.1.rep) (Q i)=0
    rw [(quad i).eval_smul,prop,mul_zero]
  · rintro ⟨p,a⟩ hp ⟨t,b⟩ ht eq
    have ap := pos _ hp
    have bt := pos _ ht
    change a • p.rep=b • t.rep at eq
    have proj : p=t := by rw [←mk p a ap,←mk t b bt]; congr 1
    subst t
    exact congrArg (Sigma.mk p) ((smul_left_injective k p.rep_ne_zero) eq)
  · intro z hz
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hz
    let p := Projectivization.mk k z nz
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k z nz
    change (a:k) • z = p.rep at rep
    have hit : p∈D := (quadricZeroCentre_mem_rays Q p).mpr fun i ↦ by
      rw [←rep,(quad i).eval_smul,(Finset.mem_filter.mp mem).2 i,mul_zero]
    refine ⟨⟨p,(a:k)⁻¹⟩,Finset.mem_sigma.mpr ⟨hit,Finset.mem_erase.mpr ⟨inv_ne_zero a.ne_zero,Finset.mem_univ _⟩⟩,?_⟩
    change (a:k)⁻¹ • p.rep = z
    rw [←rep,inv_smul_smul₀ a.ne_zero]
  · intro c _; rfl

end DimensionGrowth
