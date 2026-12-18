/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionImages
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroCount
public import DimensionGrowth.Sharp.Neighbours
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InvariantRankZeroCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane

open SharpNear

theorem direction_singular {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (u a b : Vec K n) (hom : F.IsHomogeneous 3) (eq : polar F u = linForm a * linForm b)
    (ha : a ⬝ᵥ u = 0) (hb : b ⬝ᵥ u = 0) : u ∈ singularCone F := by
  have diff (x) := rankZero_polarDifference F u a b x eq ha hb
  have zero : eval (0 : Vec K n) F = 0 := by simpa using hom.eval_smul (0:K) (0 : Vec K n)
  have hu : eval u F = 0 := by
    have t := diff 0
    rw [zero] at t
    simpa using t
  refine ⟨hu,fun i ↦ ?_⟩
  have vanish (x : Vec K n) : eval u (polar F x) = 0 := by
    have p : eval x (polar F u) = (a ⬝ᵥ x)*(b ⬝ᵥ x) := by simp [eq,linForm,dotProduct]
    have sum := cubic_add_polars hom x u
    rw [hu,p] at sum
    linear_combination diff x - sum
  simpa [polar,Pi.single_apply,ite_smul] using vanish (Pi.single i 1)

theorem hyperplaneImages (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (pe : 0 < e) (tiny : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-6*η) →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) → S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, ∀ z ∈ S, ∀ hu : z-x ∈ D, z-x ∉ vertex F →
        CardBound (D.mkQ '' {v ∈ S | v ∈ LinearMap.ker (dotProductEquiv K _ (L ⟨z-x,hu⟩))})
          (e * planeHeight D * B^((n:ℝ)-4+η))) →
      CardBound S (C*B^((n:ℝ)-2)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A η hA hη
  obtain ⟨l,hl,minima⟩ := lattice K n
  obtain ⟨d,pd,old⟩ := twoShortDirections_rankZero_of_hyperplaneImages lattice flag K n hn A η e hA hη pe
  have ap := zero_lt_one.trans_le hA
  have lp := zero_lt_one.trans_le hl
  let m := c*(l*A)+e
  have mp : 0 < m := by dsimp [m]; positivity
  obtain ⟨k,pk,near⟩ := Result.sharpNeighbours K n 1 m mp
  refine ⟨max (d*A) k,lt_max_of_lt_right pk,?_⟩
  intro F H E D a L B S cubic big coeff inv free sub rank prod width strict ker factor radical on regular
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  by_cases small : B^(4*η) ≤ A
  · apply (old F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical on regular).weaken
    have lim := (Real.rpow_le_rpow_of_exponent_le unit (show η ≤ 4*η by linarith)).trans small
    rw [Real.rpow_add bp]
    calc
      _ = d*B^η*B^((n:ℝ)-2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left lim pd.le).trans
        (le_max_left _ _)) (by positivity)
  have jsize : planeHeight D ≤ (l*A)*B^(1-6*η) := by
    have j := (minima D).1
    rw [rank] at j
    simp [Fin.prod_univ_succ] at j
    exact j.trans ((mul_le_mul_of_nonneg_left strict lp.le).trans_eq (mul_assoc ..).symm)
  have orig := images F H E D B cubic big coeff inv free sub rank prod
  have imgs : CardBound (D.mkQ '' S) (m*B^((n:ℝ)-2-5*η)) := by
    apply (orig.subset (Set.image_mono on)).weaken
    calc
      _ ≤ c*((l*A)*B^(1-6*η))*B^((n:ℝ)-3+η) := by gcongr
      _ = c*(l*A)*(B^(1-6*η)*B^((n:ℝ)-3+η)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add bp,show 1-6*η+((n:ℝ)-3+η) = n-2-5*η by ring]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pe.le) (by positivity)
  let R := B^(1-2*η)
  have rb : R ≤ B := (Real.rpow_le_rpow_of_exponent_le unit (show 1-2*η ≤ 1 by linarith)).trans_eq (Real.rpow_one B)
  have no (u) (_ : u ∈ D) (fit : u ∈ integralBox K n R) (nu : u ≠ 0) : u ∉ vertex F :=
    fun vert ↦ nu (free u ⟨vert,fit.1,fun i v ↦ (fit.2 i v).trans rb⟩)
  have ann (u) (hu : u ∈ D) : a ⬝ᵥ u = 0 := show u ∈ LinearMap.ker (dotProductEquiv K _ a) from
    ker ▸ inv.2.1 (sub hu)
  have sing : (D : Set _) ⊆ singularCone F := fun u hu ↦
    direction_singular F u a (L ⟨u,hu⟩) cubic.1 (factor ⟨u,hu⟩) (ann u hu) (radical _ u hu)
  have span : integralBoxSpan D R = D := by
    refine Submodule.eq_of_le_of_finrank_le (integralBoxSpan_le ..) ?_
    rw [rank]
    apply rank_of_relMinimum_lt D rank.ge
    have qp := zero_le_one.trans (relMinimum_one_le D (by decide) rank.ge)
    calc
      _ ≤ _ := (le_mul_of_one_le_left qp (relMinimum_one_le D le_rfl (by omega))).trans strict
      _ < B^(4*η)*B^(1-6*η) := mul_lt_mul_of_pos_right (not_le.mp small) (by positivity)
      _ = R := by rw [← Real.rpow_add bp]; congr 1; ring
  refine (near F S B (5*η) (2*η) η D (fun _ ↦ D) cubic unit (fun _ h ↦ (on h).2)
    hη (by linarith) (by linarith) (by rw [rank]; push_cast; linarith) sing (fun _ ↦ le_rfl) imgs
    no (fun _ _ _ _ _ h _ ↦ ⟨0,h⟩) ?_).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  intro i
  change imageLimit S D R B η m
  unfold imageLimit
  dsimp only
  rw [span,rank]
  intro u hu fit nu
  have jpos : 0 < planeHeight D := Height.mulHeight_pos _
  rcases Set.eq_empty_or_nonempty (origins S u) with empty | ⟨x,hx,hz⟩
  · rw [empty,Set.image_empty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  have nv := no u hu fit nu
  have xz : x+u-x ∈ D := by simpa using hu
  have bound := regular x hx (x+u) hz xz (by simpa using nv)
  rw [show L ⟨x+u-x,xz⟩ = L ⟨u,hu⟩ from congrArg L (Subtype.ext (add_sub_cancel_left ..))] at bound
  refine (bound.subset (Set.image_mono ?_)).weaken ?_
  · rintro v ⟨sv,sw⟩
    have ov := on sv
    have yy : a ⬝ᵥ v ≠ 0 := fun eq ↦ ov.1 (ker ▸ (show v ∈ LinearMap.ker (dotProductEquiv K _ a) from eq))
    have id := rankZero_polarDifference F u a (L ⟨u,hu⟩) v (factor ⟨u,hu⟩) (ann _ hu) (radical ⟨u,hu⟩ u hu)
    rw [(on sw).2.2,ov.2.2,sub_zero] at id
    exact ⟨sv,(mul_eq_zero.mp id.symm).resolve_left yy⟩
  · push_cast
    rw [show (n:ℝ)-2-2+η = n-4+η by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end DimensionGrowth.SharpPlane
