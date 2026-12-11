/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension

/-! The joint displacement–frequency budget on the original finite grids. -/

public noncomputable section
open scoped BigOperators Classical
open MvPolynomial

namespace DimensionGrowth

/-- The coordinates embed into the algebraic closure without changing their
cardinalities. The integer grid width is the floor of its real upper bound. -/
private theorem grid_count {k : Type} [Field k] [Fintype k] [DecidableEq k] {m b e : ℕ}
    (S : Set (Vec (Alg k) m)) (hS : complexity S b) (hd : dimAtMost S e)
    (G : Finset (Vec k m)) (X : ℝ) (hX : 1 ≤ X)
    (hG : ∀ i, ((G.image (fun x ↦ x i)).card : ℝ) ≤ X) (c : ℝ) (hc : 0 ≤ c)
    (grid : ∀ (Z : Set (Vec (Alg k) m)) (D : Fin m → Finset (Alg k)) (e L : ℕ),
      1 ≤ L → complexity Z b → dimAtMost Z e → (∀ i, (D i).card ≤ L) →
      CardBound (Z ∩ gridSet D) (c*L^e)) :
    ((G.filter (geomGrid S)).card : ℝ) ≤ c*X^e := by
  let ι : k ↪ Alg k := ⟨_, (algebraMap k (Alg k)).injective⟩
  let D := fun i : Fin m ↦ (G.image (fun x ↦ x i)).map ι
  let emb : Vec k m ↪ Vec (Alg k) m := ⟨extendVec (algebraMap k (Alg k)),
    fun _ _ h ↦ funext fun i ↦ ι.injective (congrFun h i)⟩
  have hD (i : Fin m) : (D i).card ≤ ⌊X⌋₊ := by
    simpa [D] using Nat.le_floor (hG i)
  obtain ⟨hfin, hcount⟩ := grid S D e ⌊X⌋₊ ((Nat.one_le_floor_iff _).mpr hX) hS hd hD
  let F := G.filter (geomGrid S)
  have hsub : ((F.map emb : Finset _) : Set _) ⊆ S ∩ gridSet D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hxG, hxS⟩ := Finset.mem_filter.mp hx
    exact ⟨hxS, fun i ↦ Finset.mem_map.mpr ⟨x i, Finset.mem_image_of_mem _ hxG, rfl⟩⟩
  have hcard : F.card ≤ (S ∩ gridSet D).ncard := by
    simpa using Set.ncard_le_ncard hsub hfin
  calc
    _ ≤ ((S ∩ gridSet D).ncard : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hcount.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (by linarith)) _) hc)

/-- The dyadic factors from the coordinate grid cost at most 2^(skN).
The prescribed weight leaves the summable factor 4^(-s) for every codimension. -/
private theorem annulus_bound (N j s k₀ : ℕ) (hj : j ≤ N) (c A L Y : ℝ)
    (hc : 0 ≤ c) (hA : 1 ≤ A) (hL : 0 < L) (hY : 0 ≤ Y) :
    c*(A*(2:ℝ)^(s*k₀)*L)^(N-j) *
      (A*L^(-(N:ℤ))*(2:ℝ)^(-((s*(N*k₀+2):ℕ):ℤ))*(A*Y)) ≤
      (c*A^(N+2)*Y*L^(-(j:ℤ))) * (1/4:ℝ)^s := by
  let e := N-j
  have he : e+j=N := Nat.sub_add_cancel hj
  have hA0 := zero_le_one.trans hA
  have hsc : (A*(2:ℝ)^(s*k₀))^e ≤ (A*(2:ℝ)^(s*k₀))^N :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num)))
      (Nat.sub_le _ _)
  have hLc : L^e * L^(-(N:ℤ)) = L^(-(j:ℤ)) := by
    rw [← he, Nat.cast_add, zpow_neg, zpow_add₀ hL.ne', zpow_natCast, zpow_natCast,
      zpow_neg, zpow_natCast]
    field_simp
  have hdy : ((2:ℝ)^(s*k₀))^N * (2:ℝ)^(-((s*(N*k₀+2):ℕ):ℤ)) = (1/4:ℝ)^s := by
    rw [← pow_mul, zpow_neg, zpow_natCast,
      show s*(N*k₀+2) = s*k₀*N+2*s by ring, pow_add, pow_mul (2:ℝ) 2 s]
    rw [show (2:ℝ)^2 = 4 by norm_num, one_div, inv_pow]
    field_simp
  calc
    _ = c*A^2*Y*(L^e*L^(-(N:ℤ)))*(A*(2:ℝ)^(s*k₀))^e*
        (2:ℝ)^(-((s*(N*k₀+2):ℕ):ℤ)) := by rw [mul_pow]; dsimp only [e]; ring
    _ ≤ c*A^2*Y*(L^e*L^(-(N:ℤ)))*(A*(2:ℝ)^(s*k₀))^N*
        (2:ℝ)^(-((s*(N*k₀+2):ℕ):ℤ)) := by gcongr
    _ = _ := by
      rw [hLc, mul_pow, pow_add, ← hdy]
      ring

/-- The displacement and frequency budget follows from `Claim.boxesAndGrid`. Its constant is
uniform in the support, both scales, the decay annuli and their grids. -/
theorem displacementBudget_of_boxes (boxes : Claim.boxesAndGrid) : Claim.dyadicDisplacementBudget := by
  intro n k₀ b A hA
  let N := n+n
  obtain ⟨c₀, grid⟩ := boxes.2 b N
  let c := max c₀ 1
  let U := c*A^(N+2)
  have hc : 0 ≤ c := le_trans zero_le_one (le_max_right _ _)
  have hA0 := zero_le_one.trans hA
  have hU : 0 ≤ U := mul_nonneg hc (pow_nonneg hA0 _)
  refine ⟨2*U, ?_⟩
  intro k _ _ _ S j β θ B hcompl hcod hB hθ _ L Q G w v hG hw hsupp hv mass
  have hB1 : 1 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow hB1 hθ.le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hY : 0 ≤ Q^β := Real.rpow_nonneg (Real.rpow_nonneg hBpos.le _) _
  let M := U*Q^β*L^(-(j:ℤ))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have decay (s : ℕ) : mass s ≤ M*(1/4:ℝ)^s := by
    rcases hcod with hS | ⟨hj, hd⟩
    · have hz (x) : v x = 0 := hsupp x (by simp [geomGrid, hS])
      simpa [mass, hz] using (mul_nonneg hM (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) s))
    let X := A*(2:ℝ)^(s*k₀)*L
    have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))) hL1
    let F := (G s).filter (geomGrid S)
    have hcnt : (F.card : ℝ) ≤ c*X^(N-j) := by
      apply grid_count S hcompl (dimAtMost_of_affineDim_le S hd) (G s) X hX (hG s) c hc
      intro Z D e W hW hZ he hD
      obtain ⟨hfin, hsize⟩ := grid (Alg k) Z D e W hW hZ he hD
      exact ⟨hfin, hsize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    let W := A*L^(-(N:ℤ))*(2:ℝ)^(-((s*(N*k₀+2):ℕ):ℤ))
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hweight (x) : |w s x| ≤ W := by
      simpa only [W, N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, two_mul] using hw s x
    have hsum : mass s = ∑ x ∈ F, |w s x| * ‖v x‖ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro x hx hfalse
      have hbad : ¬ geomGrid S x := fun h ↦ hfalse (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp [hsupp x hbad]
    calc
      mass s ≤ (F.card : ℝ)*(W*(A*Q^β)) := by
        rw [hsum]
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := F)
          (fun x _ ↦ mul_le_mul (hweight x) (hv x) (norm_nonneg _) hW)
      _ ≤ c*X^(N-j)*(W*(A*Q^β)) :=
        mul_le_mul_of_nonneg_right hcnt (mul_nonneg hW (mul_nonneg hA0 hY))
      _ ≤ _ := annulus_bound N j s k₀ hj c A L (Q^β) hc hA hL hY
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hm : Summable mass := (hgeo.mul_left M).of_nonneg_of_le
    (fun s ↦ Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))) decay
  have htotal : ∑' s, mass s ≤ 2*U*Q^β*L^(-(j:ℤ)) := calc
    _ ≤ ∑' s : ℕ, M*(1/4:ℝ)^s := hm.tsum_le_tsum decay (hgeo.mul_left M)
    _ ≤ M*2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) hM
    _ = _ := by dsimp only [M]; ring
  refine ⟨hm, htotal, fun hexp ↦ htotal.trans ?_⟩
  have hscale : Q^β * L^(-(j:ℤ)) = B^((1+θ)*β-θ*j) := by
    dsimp only [Q, L]
    rw [← Real.rpow_mul_intCast hBpos.le, ← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos]
    congr 1
    push_cast
    ring
  rw [mul_assoc, hscale]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 hexp) (by positivity)

/-- Displacement budget before reducing the lattice points. On each annulus the
absolute weights of all lifts of a residue are added. An extra decay exponent
`d` pays for fibres of cardinality at most `A * 2^(s*d)`. -/
theorem displacementBudget_with_fibres (boxes : Claim.boxesAndGrid)
    (n k₀ b d : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
      (S : Set (Vec (Alg k) (n+n))) (j : ℕ) (β θ B : ℝ),
      complexity S b → codimAtLeast S j → 2 ≤ B → 0 < θ → θ < 1 →
      let L := B^θ; let Q := B^(1+θ)
      ∀ {α : Type*} (F : ℕ → Finset α) (red : α → Vec k (n+n))
        (a : ℕ → α → ℂ) (v : Vec k (n+n) → ℂ),
        (∀ s i, (((F s).image (fun x ↦ red x i)).card : ℝ) ≤ A*(2:ℝ)^(s*k₀)*L) →
        (∀ s y, (((F s).filter (fun x ↦ red x = y)).card : ℝ) ≤ A*(2:ℝ)^(s*d)) →
        (∀ s, ∀ x ∈ F s, ‖a s x‖ ≤ A*L^(-(2*n:ℤ))*(2:ℝ)^(-((s*(2*n*k₀+2+d):ℕ):ℤ))) →
        (∀ y, ¬geomGrid S y → v y = 0) → (∀ y, ‖v y‖ ≤ A*Q^β) →
        let mass := fun s ↦ ∑ x ∈ F s, ‖a s x‖ * ‖v (red x)‖
        Summable mass ∧ (∑' s, mass s) ≤ C*Q^β*L^(-(j:ℤ)) ∧
          ((1+θ)*β-θ*j ≤ n-3-θ → (∑' s, mass s) ≤ C*B^((n:ℝ)-3-θ)) := by
  have hA0 := zero_le_one.trans hA
  have hAA : A ≤ A*A := le_mul_of_one_le_right hA0 hA
  obtain ⟨C, hC⟩ := displacementBudget_of_boxes boxes n k₀ b (A*A) (hA.trans hAA)
  refine ⟨C, ?_⟩
  intro k _ _ _ S j β θ B hS hj hB hθ hθ' L Q α F red a v hgrid hfibre ha hsupp hv mass
  let G := fun s ↦ (F s).image red
  let fibre := fun s y ↦ (F s).filter (fun x ↦ red x = y)
  let w := fun s y ↦ ∑ x ∈ fibre s y, ‖a s x‖
  have hw0 (s y) : 0 ≤ w s y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL : 0 < L := Real.rpow_pos_of_pos (by linarith) _
  have hG (s i) : (((G s).image (fun x ↦ x i)).card : ℝ) ≤ A*A*(2:ℝ)^(s*k₀)*L := by
    rw [Finset.image_image]
    exact (hgrid s i).trans (by gcongr)
  have hw (s y) : |w s y| ≤ A*A*L^(-(2*n:ℤ))*(2:ℝ)^(-(s*(2*n*k₀+2):ℤ)) := by
    let W := A*L^(-(2*n:ℤ))*(2:ℝ)^(-((s*(2*n*k₀+2+d):ℕ):ℤ))
    have hW : 0 ≤ W := by dsimp [W]; positivity
    calc
      |w s y| = w s y := abs_of_nonneg (hw0 s y)
      _ ≤ ((fibre s y).card:ℝ)*W := by
        simpa only [w, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
          (s := fibre s y) (fun x hx ↦ ha s x (Finset.mem_filter.mp hx).1)
      _ ≤ A*(2:ℝ)^(s*d)*W := mul_le_mul_of_nonneg_right (hfibre s y) hW
      _ = _ := by
        dsimp only [W]
        rw [Nat.mul_add, Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        push_cast
        rw [zpow_neg (2:ℝ) ((s:ℤ)*d), ← Nat.cast_mul, zpow_natCast]
        field_simp
  have hv' (y) : ‖v y‖ ≤ A*A*Q^β :=
    (hv y).trans (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg (by positivity) _))
  have hmass (s) : (∑ y ∈ G s, |w s y| * ‖v y‖) = mass s := by
    simp_rw [abs_of_nonneg (hw0 s _), w, Finset.sum_mul]
    calc
      _ = ∑ y ∈ G s, ∑ x ∈ fibre s y, ‖a s x‖ * ‖v (red x)‖ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hx ↦ by
          rw [(Finset.mem_filter.mp hx).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem red hx) _
  simpa only [hmass] using hC k S j β θ B hS hj hB hθ hθ' G w v hG hw hsupp hv'

end DimensionGrowth
