/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMixedPolar
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.DoubleCentreVertexLift
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A direction outside a reduced cubic gives a proper polar on every
irreducible factor. Plane Bézout bounds the rational projective polar
points uniformly in the original finite field. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem planeIntersection_reduced_factors {d e : ℕ} {F T : Poly k 3}
    (hom : F.IsHomogeneous d) (nz : F≠0) (th : T.IsHomogeneous e)
    (proper : ∀ P, Irreducible P → P∣F → ¬P∣T) (S : Finset (Point k 3))
    (inside : ∀ x∈S,x∈hypersurface F) (cut : ∀ x∈S,x∈hypersurface T) : S.card≤d*e := by
  classical
  induction d using Nat.strong_induction_on generalizing F S with
  | ind d ih =>
    by_cases unit : IsUnit F
    · have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (unit.map (eval x.rep)).ne_zero (inside x hx)
      simp [empty]
    by_cases irr : Irreducible F
    · exact projectivePlaneIntersection_card hom irr th (proper F irr dvd_rfl) S inside cut
    obtain ⟨A,B,fac,na,nb⟩ : ∃ A B,F=A*B ∧ ¬IsUnit A ∧ ¬IsUnit B := by
      by_contra! no
      exact irr ⟨unit,fun a b he ↦ or_iff_not_imp_left.mpr (no a b he)⟩
    have prod : A*B≠0 := fac ▸ nz
    have a := left_ne_zero_of_mul prod
    have b := right_ne_zero_of_mul prod
    have da : A.totalDegree≠0 := mt (isUnit_iff_totalDegree_eq_zero a).mpr na
    have db : B.totalDegree≠0 := mt (isUnit_iff_totalDegree_eq_zero b).mpr nb
    have add : A.totalDegree+B.totalDegree=d := (totalDegree_mul_of_isDomain a b).symm.trans (fac ▸ hom.totalDegree nz)
    have hh : (A*B).IsHomogeneous d := fac ▸ hom
    let U := S.filter (·∈hypersurface A)
    let V := S.filter (·∈hypersurface B)
    have ca := ih A.totalDegree (by omega) (hh.of_mul_left b) a
      (fun P hp dv ↦ proper P hp (fac ▸ dvd_mul_of_dvd_left dv B)) U
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun x hx ↦ cut x (Finset.mem_filter.mp hx).1)
    have cb := ih B.totalDegree (by omega) (hh.of_mul_right a) b
      (fun P hp dv ↦ proper P hp (fac ▸ dvd_mul_of_dvd_right dv A)) V
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun x hx ↦ cut x (Finset.mem_filter.mp hx).1)
    have all : S⊆U∪V := by
      intro x hx
      have h : eval x.rep (A*B)=0 := fac ▸ inside x hx
      rw [map_mul,mul_eq_zero] at h
      exact Finset.mem_union.mpr (h.imp (fun z ↦ Finset.mem_filter.mpr ⟨hx,z⟩) (fun z ↦ Finset.mem_filter.mpr ⟨hx,z⟩))
    exact (Finset.card_le_card all).trans ((Finset.card_union_le ..).trans
      ((Nat.add_le_add ca cb).trans_eq (by rw [←Nat.add_mul,add])))

theorem ternaryReduced_polarPoints [Fintype k] {F : Poly k 3} (hom : F.IsHomogeneous 3)
    (sq : Squarefree F) (large : 3<ringChar k) (u : Vec k 3) (outside : eval u F≠0) :
    let S := hypersurface F ∩ hypersurface (polar F u)
    S.ncard≤6 := by
  classical
  intro S
  have nz : F≠0 := fun eq ↦ outside (eq ▸ map_zero _)
  have proper (P : Poly k 3) (irr : Irreducible P) (div : P∣F) : ¬P∣polar F u := by
    obtain ⟨Q,fac⟩ := div
    have prod : P*Q≠0 := fac ▸ nz
    have nQ := right_ne_zero_of_mul prod
    have pp := (show (P*Q).IsHomogeneous 3 from fac ▸ hom).of_mul_left nQ
    have dp : P.totalDegree≠0 := mt (isUnit_iff_totalDegree_eq_zero irr.ne_zero).mpr irr.not_isUnit
    have deg : P.totalDegree≤3 := (totalDegree_le_of_dvd_of_isDomain (fac ▸ dvd_mul_right P Q) nz).trans hom.totalDegree_le
    have atP : eval u P≠0 := left_ne_zero_of_mul (show eval u P*eval u Q≠0 by rwa [←map_mul,←fac])
    have char : (P.totalDegree:k)≠0 := fun h ↦ (deg.trans_lt large).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero dp) ((ringChar.spec k _).mp h))
    have val : eval u (polar P u)=(P.totalDegree:k)*eval u P := by
      simpa only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,eval_X,map_nsmul,map_natCast,nsmul_eq_mul] using congrArg (eval u) pp.sum_X_mul_pderiv
    have np : polar P u≠0 := fun e ↦ (mul_ne_zero char atP) (val.symm.trans (e ▸ map_zero _))
    have notDP : ¬P∣polar P u := by
      intro dvd
      have lower := totalDegree_le_of_dvd_of_isDomain dvd np
      obtain ⟨t,dt⟩ := Nat.exists_eq_succ_of_ne_zero dp
      have ph := polar_homogeneous (by rwa [dt] at pp : P.IsHomogeneous (t+1)) u
      have upper := ph.totalDegree_le
      omega
    intro dvd
    rw [fac,polar_product] at dvd
    have pr : P∣polar P u*Q := (dvd_add_left (dvd_mul_right P _)).mp dvd
    have qdiv := (irr.prime.dvd_or_dvd pr).resolve_left notDP
    exact irr.not_isUnit ((IsRelPrime.of_squarefree_mul (fac ▸ sq)) dvd_rfl qdiv)
  have fin := Set.toFinite S
  have cap := planeIntersection_reduced_factors hom nz (cubicPolar_homogeneous hom u) proper fin.toFinset
    (fun x hx ↦ (fin.mem_toFinset.mp hx).1) (fun x hx ↦ (fin.mem_toFinset.mp hx).2)
  simpa only [Set.ncard_eq_toFinset_card S fin] using cap

end DimensionGrowth
