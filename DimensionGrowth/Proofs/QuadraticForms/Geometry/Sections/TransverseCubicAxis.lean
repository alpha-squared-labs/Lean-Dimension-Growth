/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPoles
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A coefficient-uniform choice of the first two columns of the ternary section in the count for
nonnormal cubics and cones with plane cubic base. For a centre u outside the cubic, the parallel
lines with a multiple root meet F and its proper polar. Their offsets lie in a proper
constructible set of bounded complexity. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Project the intersection of the cubic and a nonzero polar along an
arbitrary direction. Even when the projection direction differs from the
polar direction, the image admits a uniform proper equation. -/
theorem cubicPolar_projectionCertificate (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ d u : Vec k n, polar F d ≠ 0 →
        ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ v, eval v P ≠ 0 →
          ∀ t : k, eval (t • u + v) F = 0 → eval (t • u + v) (polar F d) ≠ 0 := by
  obtain ⟨c,complex⟩ := parametrizedImage_complexity n 1 n (n+3+1) 1
  refine ⟨c*c,?_⟩
  intro k _ _ _ F hom irr d u nz
  let Q := polar F d
  have quad : Q.IsHomogeneous 2 := cubicPolar_homogeneous hom d
  have proper : ¬ F ∣ Q := by
    intro dvd
    have h := totalDegree_le_of_dvd_of_isDomain dvd nz
    rw [hom.totalDegree irr.ne_zero,quad.totalDegree nz] at h
    omega
  let Z : Chart k n := ⟨[F,Q],[]⟩
  have on (x) : x ∈ Z.carrier ↔ eval x F = 0 ∧ eval x Q = 0 := by simp [Z,Chart.carrier]
  have bounded : Z.bounded 3 := by
    refine ⟨by simp [Z],?_⟩
    simp [Z,hom.totalDegree_le,quad.totalDegree_le.trans (by decide : 2 ≤ 3)]
  have origin {h : Poly k n} {d : ℕ} (hh : h.IsHomogeneous (d+1)) : eval 0 h = 0 := by
    rw [eval_zero]; exact hh.coeff_eq_zero (d := 0) (by simp)
  obtain ⟨e,dim,codim⟩ := properIntersection_dimension F Q irr proper Z.carrier
    ⟨0,(on 0).mpr ⟨origin hom,origin quad⟩⟩ (fun x hx ↦ ((on x).mp hx).1) (fun x hx ↦ ((on x).mp hx).2)
  let shift (i : Fin n) : Poly k (n+1) := X (i.castAdd 1) - C (u i)*X ((0 : Fin 1).natAdd n)
  let bad := parametrizedImage Z.carrier shift
  have degrees (i) : (shift i).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
  have dimBad : dimAtMost bad (n-1 : ℕ) := by
    apply dimAtMost_of_affineDim_le
    apply (parametrizedImage_dimension Z.carrier shift).trans
    rw [dim]
    exact_mod_cast (show e+1 ≤ n-1 by omega)
  obtain ⟨P,np,dp,van⟩ := bounded_equation_of_dim_lt bad
    (complex k Z.carrier shift (Chart.complexity_carrier bounded) degrees) dimBad (by omega)
  refine ⟨P,np,dp,?_⟩
  intro v good t root tangent
  apply good (van v ?_)
  refine ⟨t • u+v,(on _).mpr ⟨root,tangent⟩,fun _ ↦ t,?_⟩
  funext i
  simp [shift,Fin.append_left,Fin.append_right,-Fin.natAdd_eq_addNat]
  ring

/-- In the projection direction itself the certificate ensures simple
finite intersections, including for a centre lying on the cubic. -/
theorem cubicParallelOffset_certificate (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ u : Vec k n, polar F u ≠ 0 →
        ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ v, eval v P ≠ 0 →
          ∀ t : k, eval (t • u + v) F = 0 → eval (t • u + v) (polar F u) ≠ 0 := by
  obtain ⟨D,certificate⟩ := cubicPolar_projectionCertificate n hn
  exact ⟨D,fun k _ _ _ F hom irr u ↦ certificate k F hom irr u u⟩

theorem transverseCubic_offsets (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ u : Vec k n, eval u F ≠ 0 →
        ∃ b : Fin n → Fin (D+1), let v (i) := ((b i).val:k)
          ∀ t : k, eval (t • u + v) F = 0 → eval (t • u + v) (polar F u) ≠ 0 := by
  obtain ⟨D,chooseCert⟩ := cubicParallelOffset_certificate n hn
  refine ⟨D,?_⟩
  intro k _ _ _ F hom irr u out
  have qu : eval u (polar F u) = 3 * eval u F := by
    simpa only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,eval_X,nsmul_eq_mul,map_ofNat,Nat.cast_ofNat]
      using congrArg (eval u) hom.sum_X_mul_pderiv
  obtain ⟨P,np,dp,cert⟩ := chooseCert k F hom irr u
    (fun z ↦ (mul_ne_zero (by norm_num) out) (qu.symm.trans (z ▸ map_zero _)))
  obtain ⟨b,good⟩ := boundedPolynomialValue P np dp
  exact ⟨b,cert _ good⟩

variable {k : Type} [Field k] {n : ℕ}

/-- A line with three simple geometric intersections and an exterior
direction. Both integer columns come from fixed grids. -/
theorem boundedCubic_transverseAxis (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F →
      ∃ (a : Fin n → Fin 4) (b : Fin n → Fin (D+1)),
        let u (i) := ((a i).val:k)
        let v (i) := ((b i).val:k)
        eval u F ≠ 0 ∧ ∃ S : Finset k, S.card = 3 ∧ (∀ t, t ∈ S ↔ eval (t • u+v) F = 0) ∧
          ∀ t ∈ S, eval (t • u+v) (polar F u) ≠ 0 := by
  obtain ⟨D,offset⟩ := transverseCubic_offsets n hn
  refine ⟨D,?_⟩
  intro k _ _ _ F hom irr
  obtain ⟨a,out⟩ := boundedPolynomialValue F irr.ne_zero hom.totalDegree_le
  let u i := ((a i).val:k)
  obtain ⟨b,simple⟩ := offset k F hom irr u out
  let v i := ((b i).val:k)
  let L := Fintype.linearCombination k ![u,v]
  have val (t : Vec k 2) : L t = t 0 • u + t 1 • v := by simp [L,Fintype.linearCombination_apply,Fin.sum_univ_two]
  let H := linearPullback L F
  let e : Vec k 2 := Pi.single 0 1
  have centre : L e = u := by simp [val,e]
  have chart (t : k) : L ![t,1] = t • u+v := by simp [val]
  have root (t : k) : eval ![t,1] H = eval (t • u+v) F := (eval_linearPullback ..).trans (congrArg (fun x ↦ eval x F) (chart t))
  have outside : eval e H ≠ 0 := by rwa [show H = _ from rfl,eval_linearPullback,centre]
  have dH : pderiv 0 H = linearPullback L (polar F u) := by
    simpa [e,polar,Pi.single_apply,ite_smul,centre,H] using polar_linearPullback L F e
  obtain ⟨S,size,zeros⟩ := binaryCubic_simpleRoots (homogeneous_linearPullback L hom) outside (fun t ht ↦ by
    rw [dH,eval_linearPullback,chart]
    exact simple t ((root t).symm.trans ht))
  have roots (t) : t ∈ S ↔ eval (t • u+v) F = 0 := (zeros t).trans ((root t).congr_left)
  exact ⟨a,b,out,S,size,roots,fun t ht ↦ simple t ((roots t).mp ht)⟩

end DimensionGrowth
