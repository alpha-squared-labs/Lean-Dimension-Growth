/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionImages
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane

/-! Summation of the actual differences on the nonexceptional rank-zero
fibres of an invariant cubic section. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Choose one actual representative in each occupied fibre of π.
For a fixed difference from this representative, the π-image recovers
the point. This allows an independent cost for each possible difference. -/
theorem count_by_actualDifferences {V Q : Type*} [AddGroup V]
    (S U : Set V) (π : V → Q) {i d j : ℝ}
    (images : CardBound (π '' S) i) (differences : CardBound U d) (hj : 0 ≤ j)
    (possible : ∀ x ∈ S, ∀ y ∈ S, π x = π y → x ≠ y → x-y ∈ U)
    (each : ∀ u ∈ U, CardBound (π '' {x ∈ S | ∃ y ∈ S, π x = π y ∧ x-y = u}) j) :
    CardBound S (i + d*j) := by
  classical
  let r (q : Q) : V := if h : q ∈ π '' S then h.choose else 0
  have repr (x : V) (hx : x ∈ S) : r (π x) ∈ S ∧ π (r (π x)) = π x := by
    have inside : π x ∈ π '' S := Set.mem_image_of_mem π hx
    simpa only [r,dite_eq_left inside] using inside.choose_spec
  let Δ (x : V) := x-r (π x)
  let first := {x ∈ S | Δ x = 0}
  let rest := {x ∈ S | Δ x ≠ 0}
  have representatives : CardBound first i := by
    have maps : Set.MapsTo π first (π '' S) := fun _ hx ↦ Set.mem_image_of_mem π hx.1
    have inject : (first : Set V).InjOn π := by
      intro x hx y hy eq
      exact (sub_eq_zero.mp hx.2).trans ((congrArg r eq).trans (sub_eq_zero.mp hy.2).symm)
    exact ⟨Set.Finite.of_injOn maps inject images.1,
      (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn π maps inject images.1)).trans images.2⟩
  let part (u : U) := {x ∈ S | Δ x = u.val}
  have others : CardBound rest (d*j) := by
    refine cardBound_of_set_cover differences rest part ?_ hj ?_
    · intro x hx
      obtain ⟨inside,same⟩ := repr x hx.1
      have ne : x ≠ r (π x) := sub_ne_zero.mp hx.2
      exact ⟨⟨Δ x,possible x hx.1 _ inside same.symm ne⟩,hx.1,rfl⟩
    · intro u
      let bound := each u u.property
      have maps : Set.MapsTo π (part u) (π '' {x ∈ S | ∃ y ∈ S, π x = π y ∧ x-y = u.val}) := by
        intro x hx
        have h := repr x hx.1
        exact Set.mem_image_of_mem π ⟨hx.1,_,h.1,h.2.symm,hx.2⟩
      have inject : (part u).InjOn π := by
        intro x hx y hy eq
        have delta : x-r (π x) = y-r (π y) := hx.2.trans hy.2.symm
        rw [eq] at delta
        exact sub_left_inj.mp delta
      exact ⟨Set.Finite.of_injOn maps inject bound.1,
        (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn π maps inject bound.1)).trans bound.2⟩
  exact (representatives.union others).subset fun x hx ↦ (eq_or_ne (Δ x) 0).elim
    (fun h ↦ Or.inl ⟨hx,h⟩) (fun h ↦ Or.inr ⟨hx,h⟩)

/-- Sum any uniform quotient-image estimate in the actual second
hyperplanes of the rank-zero branch. This applies both to the original
cubic and to a residual equation after division on a hyperplane. -/
theorem twoShortDirections_rankZero_of_hyperplaneImages (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (pe : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) → S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, ∀ z ∈ S, ∀ hu : z-x ∈ D, z-x ∉ vertex F →
        CardBound (D.mkQ '' {v ∈ S | v ∈ LinearMap.ker (dotProductEquiv K _ (L ⟨z-x,hu⟩))})
          (e * planeHeight D * B^((n:ℝ)-4+η))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A η hA hη
  obtain ⟨d,pd,differences⟩ := twoShortDirections_differenceCount lattice K n A hA
  obtain ⟨l,hl,minima⟩ := lattice K n
  let C₀ := c*(l*A)+d*e
  have hApos := zero_lt_one.trans_le hA
  have lh := zero_lt_one.trans_le hl
  have c₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨(2:ℝ)^(n*finrank ℚ K)*C₀,by positivity,?_⟩
  intro F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical on regular
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  let J := planeHeight D
  have jp : 0 < J := Height.mulHeight_pos _
  have jsize : J ≤ (l*A)*B := by
    have j := (minima D).1
    rw [rank] at j
    simp [Fin.prod_univ_succ] at j
    exact j.trans ((mul_le_mul_of_nonneg_left prod lh.le).trans_eq (mul_assoc ..).symm)
  let U := {u ∈ D | (∃ x ∈ integralBox K n B, ∃ y ∈ integralBox K n B, u = x-y) ∧ u ∉ vertex F}
  have ub : CardBound U (d*B^2/J) := (differences D B rank unit width).subset fun _ hu ↦ ⟨hu.1,hu.2.1⟩
  let I := c*J*B^((n:ℝ)-3+η)
  let G := e*J*B^((n:ℝ)-4+η)
  have original := images F H E D B cubic big coeff inv free sub rank prod
  obtain ⟨Q,inst,num,key,separate⟩ := shortFree_vertexResidues bp.le free
  let cell (t : Q) := {x | ∃ h : x ∈ S, key ⟨x,(on h).2.1⟩ = t}
  have cells (t : Q) : CardBound (cell t) (I+(d*B^2/J)*G) := by
    let T := cell t
    have within : T ⊆ S := fun _ hx ↦ hx.choose
    have imageBound : CardBound (D.mkQ '' T) I := original.subset (Set.image_mono (within.trans on))
    have samePlane {x y : Vec K n} (eq : D.mkQ x = D.mkQ y) : x-y ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero D).mp
      change D.mkQ (x-y) = 0
      rw [map_sub,eq,sub_self]
    apply count_by_actualDifferences T U D.mkQ imageBound ub (by dsimp only [G]; positivity)
    · intro x hx y hy eq distinct
      obtain ⟨sx,kx⟩ := hx
      obtain ⟨sy,ky⟩ := hy
      have ox := on sx
      have oy := on sy
      refine ⟨samePlane eq,⟨x,ox.2.1,y,oy.2.1,rfl⟩,fun vert ↦ ?_⟩
      exact distinct (congrArg (fun h : integralBox K n B ↦ h.val) (separate _ _ (kx.trans ky.symm) vert))
    · intro u hu
      let P := {z ∈ T | ∃ x ∈ T, D.mkQ z = D.mkQ x ∧ z-x = u}
      change CardBound (D.mkQ '' P) G
      rcases Set.eq_empty_or_nonempty P with empty | ⟨z,hz⟩
      · rw [empty,Set.image_empty]
        exact ⟨Set.finite_empty,by simp; dsimp only [G]; positivity⟩
      obtain ⟨zt,x,xt,_,ux⟩ := hz
      let b := L ⟨u,hu.1⟩
      let W := LinearMap.ker (dotProductEquiv K _ b)
      have fixed {v w : Vec K n} (eq : v-w = u) : polar F (v-w) = linForm a * linForm b := by
        rw [eq]
        exact factor ⟨u,hu.1⟩
      have rb (v : Vec K n) (hv : v ∈ D) : b ⬝ᵥ v = 0 := radical ⟨u,hu.1⟩ v hv
      have xz : z-x ∈ D := ux ▸ hu.1
      have nv : z-x ∉ vertex F := ux ▸ hu.2.2
      have sectionBound := regular x (within xt) z (within zt) xz nv
      have same : L ⟨z-x,xz⟩ = b := congrArg L (Subtype.ext ux)
      rw [same] at sectionBound
      apply sectionBound.subset (Set.image_mono ?_)
      rintro w ⟨wt,v,vt,_,uv⟩
      have ow := on (within wt)
      have ov := on (within vt)
      have du : w-v ∈ D := uv ▸ hu.1
      have ay : a ⬝ᵥ (w-v) = 0 := show w-v ∈ LinearMap.ker (dotProductEquiv K _ a) from
        ker ▸ (inv.2.1 (sub du))
      have yy : a ⬝ᵥ v ≠ 0 := fun eq ↦ ov.1 (ker ▸ (show v ∈ LinearMap.ker (dotProductEquiv K _ a) from eq))
      have identity := rankZero_polarDifference F (w-v) a b v (fixed uv) ay (rb _ du)
      rw [add_sub_cancel,ow.2.2,ov.2.2,sub_zero] at identity
      have vin : v ∈ W := (mul_eq_zero.mp identity.symm).resolve_left yy
      have win : w ∈ W := by simpa only [sub_add_cancel] using W.add_mem (rb _ du) vin
      exact ⟨within wt,win⟩
  have total := cardBound_of_finite_cover S cell (fun x hx ↦ ⟨_,hx,rfl⟩) cells
  have iCost : I ≤ (c*(l*A))*B^((n:ℝ)-2+η) := calc
    _ ≤ c*((l*A)*B)*B^((n:ℝ)-3+η) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left jsize pc.le) (Real.rpow_nonneg bp.le _)
    _ = _ := by
      rw [show (n:ℝ)-2+η = 1+((n:ℝ)-3+η) by ring,Real.rpow_add bp 1 ((n:ℝ)-3+η),Real.rpow_one]
      ring
  have dCost : (d*B^2/J)*G = (d*e)*B^((n:ℝ)-2+η) := by
    dsimp only [G]
    rw [show (n:ℝ)-2+η = 2+((n:ℝ)-4+η) by ring,Real.rpow_add bp 2 ((n:ℝ)-4+η),Real.rpow_two]
    field_simp [jp.ne']
  have per : I+(d*B^2/J)*G ≤ C₀*B^((n:ℝ)-2+η) :=
    (add_le_add iCost dCost.le).trans_eq (add_mul ..).symm
  apply total.weaken
  rw [num,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left per (by positivity)

/-- In the rank-zero case, count any part of the original open on which
the second hyperplanes coming from actual nonvertex differences all have
nonzero cubic trace on J∩H. The two Plücker factors cancel in the sum. -/
theorem twoShortDirections_regularRankZero (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) → S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, ∀ z ∈ S, ∀ hu : z-x ∈ D, z-x ∉ vertex F →
        ∃ v ∈ LinearMap.ker (dotProductEquiv K _ (L ⟨z-x,hu⟩)) ⊓ H, eval v F ≠ 0) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨e,pe,second⟩ := rankZero_regularHyperplane_images lattice flag K n (by omega) A η hA hη
  obtain ⟨C,pc,sum⟩ := twoShortDirections_rankZero_of_hyperplaneImages lattice flag K n hn A η e hA hη pe
  refine ⟨C,pc,?_⟩
  intro F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical on regular
  apply sum F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical on
  intro x sx z sz hu nv
  let u : D := ⟨z-x,hu⟩
  have ox := on sx
  have oz := on sz
  have count := second F H E D a (L u) x z B cubic.1 big coeff inv sub rank prod ker ox.2 oz.2 ox.1
    hu nv (factor u) (radical u) (regular x sx z sz hu nv)
  exact count.subset (Set.image_mono (fun v hv ↦ ⟨hv.2,on hv.1⟩))

end DimensionGrowth
