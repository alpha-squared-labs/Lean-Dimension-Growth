/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.OrdinaryPlaneChart
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlaneResidueCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedComponentCounts

/-! The ordinary conic contribution to the strong coefficient-height cutoff over a fixed number field.
No bound for the height of the curve or its plane is needed. Deleting a
coordinate with unit normal coefficient preserves the residue, the original
box widths, and all actual points. -/

public noncomputable section
open Filter NumberField MvPolynomial
namespace DimensionGrowth

/-- A bound in the original relative box for every geometrically integral
degree-two component at an ordinary residue. The only counting input is
`Claim.otherPrimesGain`. It applies to every tangential cutoff Y, even without a lower
bound for the first minimum. -/
theorem retainedOriginalConic_count (other : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3) (Y : ℝ),
      (map red f).totalDegree = 3 → ordinaryCubicResidue (map red f) r →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 2 →
      affineCubicClosure (map (algebraMap (𝓞 K) K) f) 1 0 ∈ I →
      CardBound (retainedComponentPoints red f B Y r I) (20*B^(1/11+η)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),smoothPlaneResidue_count other K (e := 2) (Or.inl rfl) 2 η hη]
    with B big count
  intro k _ _ red sur P lo hi f r Y df ord I prime geom curve inside
  let φ := algebraMap (𝓞 K) K
  let S := retainedComponentPoints red f B Y r I
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have large : 1 ≤ B^(1/11+η) := Real.one_le_rpow one (by linarith)
  rcases S.eq_empty_or_nonempty with z | ⟨a,ha⟩
  · change CardBound S _; rw [z]; exact ⟨Set.finite_empty,by simp; positivity⟩
  rcases degreeTwoCurve_points_or_plane I prime curve with small | ⟨v,nv,plane⟩
  · let lift (x : Vec (𝓞 K) 3) := integralChartPoint (φ ∘ x)
    have into : Set.MapsTo lift S (idealPoints I) := fun _ h ↦ integralChartPoint_ideal prime h.2
    have inj : Function.Injective lift := fun _ _ eq ↦ funext fun i ↦ RingOfIntegers.coe_injective
      (congrFun (integralChartPoint_injective eq) i)
    exact ⟨Set.Finite.of_injOn into inj.injOn small.1,(Nat.cast_le.mpr
      ((Set.ncard_le_ncard_of_injOn _ into inj.injOn small.1).trans small.2)).trans (by push_cast; linarith)⟩
  obtain ⟨w,j,unit,mem⟩ := primitiveAffinePlane red sur I v nv plane a ha.2
  obtain ⟨q,dq,ir,smooth,points⟩ := ordinaryPlaneConic_model red sur f r df ord I prime geom curve inside w j unit mem a ha.1.2 ha.2
  have cap : P ≤ B^(2:ℝ) := calc
    _ ≤ 2*B^(9/22:ℝ) := hi
    _ ≤ B*B := mul_le_mul big (by simpa using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/22:ℝ) ≤ 1))
      (Real.rpow_nonneg bp.le _) bp.le
    _ = _ := by norm_num [pow_two]
  have width : B ≤ B^(2:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ) ≤ 2)
  have planeCount := count B one width q dq ir k red sur (j.removeNth r) smooth cap
  let project (x : Vec (𝓞 K) 3) := j.removeNth x
  have maps : Set.MapsTo project S {z : Vec (𝓞 K) 2 | eval z q = 0 ∧ red ∘ z = j.removeNth r ∧
      ∀ i, integralWidth (z i:K) B} := fun x hx ↦ ⟨points x hx.2,
      funext fun i ↦ congrFun hx.1.2 (j.succAbove i),fun i ↦ hx.1.1.1.2 _⟩
  have up : φ (w j.castSucc) ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (fun h ↦ unit (h ▸ red.map_zero))
  let V (x : Vec (𝓞 K) 3) : Vec K 4 := Fin.snoc (φ ∘ x) 1
  have recover (x : Vec (𝓞 K) 3) (hx : x ∈ S) :
      planeGraphLift (φ ∘ w) j (Fin.cons 1 (φ ∘ project x)) = φ (w j.castSucc) • V x := by
    have pl : ∑ l, (φ ∘ w) l * V x l = 0 := by
      have eq := hx.2 _ mem
      change eval (V x) (linForm (φ ∘ w)) = 0 at eq
      simpa only [linForm,map_sum,map_mul,eval_C,eval_X] using eq
    have chart : (V x) ∘ planeProjectionIndex j = Fin.cons 1 (φ ∘ project x) :=
      planeProjection_affineChart (φ ∘ x) j
    rw [← chart]
    exact planeGraphLift_recover (φ ∘ w) (V x) j pl
  have inj : Set.InjOn project S := by
    intro x hx y hy eq
    have id := (recover x hx).symm.trans (eq ▸ recover y hy)
    have vv := (smul_right_injective (Vec K 4) up) id
    exact funext fun i ↦ RingOfIntegers.coe_injective (by simpa only [V,Fin.snoc_castSucc,Function.comp_apply] using congrFun vv i.castSucc)
  have exponent : B^(1/(2:ℝ))/P ≤ B^(1/11:ℝ) := by
    apply (div_le_iff₀ ((Real.rpow_pos_of_pos bp _).trans_le lo)).mpr
    have e : B^(1/(2:ℝ)) = B^(1/11:ℝ)*B^(9/22:ℝ) := by rw [← Real.rpow_add bp]; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_left lo (Real.rpow_nonneg bp.le _)
  refine ⟨Set.Finite.of_injOn maps inj planeCount.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj planeCount.1)).trans (planeCount.2.trans ?_)⟩
  change 20*B^η*max 1 (B^(1/(2:ℝ))/P) ≤ _
  calc
    _ ≤ 20*B^η*B^(1/11:ℝ) :=
      mul_le_mul_of_nonneg_left (max_le (Real.one_le_rpow one (by norm_num)) exponent) (by positivity)
    _ = _ := by rw [Real.rpow_add bp]; ring

end DimensionGrowth
