/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSmallRadicalCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual

/-! The actual difference summation for two essential radical directions.
Only the count in the projected nonvertex polar for each displacement
is supplied as a hypothesis. -/

public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth

/-- The occupied classes modulo the descended original space cost its
height times one box width for each quotient dimension. -/
theorem smallRadical_quotientClasses (K : Type) [Field K] [NumberField K] (n m : ℕ) :
    ∃ C > (0:ℝ), ∀ (A : Submodule K (Vec K n)) (B : ℝ), finrank K A+m=n → 1 ≤ B →
      CardBound (A.mkQ '' integralBox K n B) (C*planeHeight A*B^m) := by
  classical
  obtain ⟨E,hE,rows⟩ := shortVertexImageWidths K n m
  let c := (3:ℝ)^finrank ℚ K
  have cp : 0 < c := by dsimp only [c]; positivity
  refine ⟨c^m*E,mul_pos (pow_pos cp _) (zero_lt_one.trans_le hE),?_⟩
  intro A B size one
  have rank : finrank K (coordinateAnnihilator A)=m := by have := coordinateAnnihilator_rank A; omega
  obtain ⟨Q,W,onto,ker,unit,prod,box⟩ := rows A rank
  let T := (Submodule.quotEquivOfEq A Q.ker ker.symm).trans (Q.quotKerEquivOfSurjective onto)
  have value (x) : T (A.mkQ x) = Q x := by simp [T,Submodule.quotEquivOfEq_mk]
  have card := (rectangularIntegralGrid K (fun i ↦ W i*B) (fun i ↦ one_le_mul_of_one_le_of_one_le (unit i) one)).1
  have maps : Set.MapsTo T (A.mkQ '' integralBox K n B) (rectBox fun i ↦ W i*B) := by
    rintro z ⟨x,hx,rfl⟩; rw [value]; exact box B one hx
  refine ⟨Set.Finite.of_injOn maps T.injective.injOn card.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn T maps T.injective.injOn card.1)).trans (card.2.trans ?_)⟩
  change c^m * ∏ i,W i*B ≤ _
  rw [Finset.prod_mul_distrib,Fin.prod_const]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right prod (pow_nonneg (zero_le_one.trans one) _))
    (pow_nonneg cp.le _)).trans_eq (by ring)

/-- For two points in one radical class the actual difference gives
a polar vanishing at the chosen representative. -/
theorem smallRadical_actualPolar {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {x y : Vec k n} (xzero : eval x F=0) (yzero : eval y F=0)
    (sing : x-y ∈ singularCone F) : eval y (polar F (x-y)) = 0 := by
  have identity := cubic_add_polars hom y (x-y)
  rw [add_sub_cancel, xzero,yzero,sing.1,zero_add,zero_add,eval_polar_eq_dot_gradient F y,
    show gradientAt F (x-y) = 0 from funext sing.2] at identity
  simpa [dot] using identity.symm

/-- If the full vertex is in A, the dimension of its vector space of
polar outputs is exactly the number of directions modulo the vertex. -/
theorem smallRadical_polarRank {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (A : Submodule k (Vec k n)) (inside : kernelSpace F ≤ A) :
    directionalRank F A + finrank k (kernelSpace F) = finrank k A := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  let f := D.comp A.subtype
  have vertex : kernelSpace F = LinearMap.ker D := by rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
  have image : f.range = A.map D := by rw [show f = _ from rfl,LinearMap.range_comp,A.range_subtype]
  have im : A.map D = Submodule.span k ((fun h ↦ polar F h) '' (A:Set _)) := calc
    _ = Submodule.span k (D '' (A:Set _)) := by simpa only [Submodule.span_eq] using (Submodule.map_span D (A:Set _))
    _ = _ := rfl
  have ker : f.ker = D.ker.comap A.subtype := by ext; rfl
  have rk := f.finrank_range_add_finrank_ker
  rw [image,im,ker,(Submodule.comapSubtypeEquivOfLe (vertex ▸ inside)).finrank_eq,← vertex] at rk
  exact rk

/-- Suppose every subset with at most one point per A-class is already bounded.
The other points can be counted using the actual nonvertex differences and
quotient images of their polar cuts. No height bound on A is required. -/
theorem shortPolarClassDifferences_of_injectiveSubsets (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (I N η : ℝ) (hI : 0<I) (hN : 0<N) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A V : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n))
      (keep : Vec K n → Prop), F.IsHomogeneous 3 → 1≤B → shortFree F B →
      (A : Set _)⊆singularCone F → V≤A → S⊆zeroBox F B →
      (∀ T ⊆ S, T.InjOn A.mkQ → CardBound T (I*B^((n:ℝ)-2+η))) →
      (∀ x∈S, ∀ y∈S, x-y∈A → x-y∉vertex F → x-y∈V ∧ keep (x-y)) →
      let R := (2:ℝ)^finrank ℚ K
      let U := integralBoxSpan V (R*B)
      (∀ h∈V, h∈integralBox K n (R*B) → keep h →
        CardBound (U.mkQ '' {x∈S | eval x (polar F h)=0}) (N*planeHeight U*B^((n:ℝ)-finrank K U-2+η))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨d,hd,diffs⟩ := shortSubspaceBox_count lattice K n
  let R := (2:ℝ)^finrank ℚ K
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  let D := d*R^n
  have dp : 0 < D := mul_pos (zero_lt_one.trans_le hd) (pow_pos (zero_lt_one.trans_le hR) _)
  let C := I + D*N
  have cp : 0 < C := add_pos hI (mul_pos dp hN)
  refine ⟨(2:ℝ)^(n*finrank ℚ K)*C,by positivity,?_⟩
  intro F A V B S keep hom one free singular subV box injectiveSets actualDiff
  let U := integralBoxSpan V (R*B)
  let j := finrank K U
  let J := planeHeight U
  let E := N*J*B^((n:ℝ)-j-2+η)
  change (∀ h ∈ V, h ∈ integralBox K n (R*B) → keep h →
    CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) E) → _
  intro each
  have bp := zero_lt_one.trans_le one
  have jp : 0 < J := Height.mulHeight_pos _
  have ep : 0 ≤ E := by dsimp only [E]; positivity
  have sub : U ≤ A := (integralBoxSpan_le ..).trans subV
  let Z := {h ∈ V | h ∈ integralBox K n (R*B) ∧ keep h}
  have short : CardBound Z (D*B^j/J) := by
    have small := diffs V (R*B) (one_le_mul_of_one_le_of_one_le hR one)
    apply (small.subset (S:=Z) (fun _ hz ↦ ⟨hz.1,hz.2.1⟩)).weaken
    change d*(R*B)^j/J ≤ D*B^j/J
    rw [mul_pow,← mul_assoc]
    apply div_le_div_of_nonneg_right _ jp.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have jn : j ≤ n := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR jn) (zero_le_one.trans hd)
  obtain ⟨T,_,num,key,separate⟩ := shortFree_vertexResidues bp.le free
  let cell (t : T) := {x | ∃ h : x ∈ S, key ⟨x,(box h).1⟩=t}
  have single (t : T) : CardBound (cell t) (C*B^((n:ℝ)-2+η)) := by
    let T₀ := cell t
    have vs : T₀ ⊆ S := fun _ h ↦ h.choose
    obtain ⟨T₁,within,bij⟩ := Set.exists_subset_bijOn T₀ A.mkQ
    have representatives := injectiveSets T₁ (within.trans vs) bij.injOn
    have qbound : CardBound (A.mkQ '' T₀) (I*B^((n:ℝ)-2+η)) := by
      rw [←bij.image_eq]
      exact ⟨representatives.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le representatives.1)).trans representatives.2⟩
    have kernel {x y : Vec K n} (eq : A.mkQ x=A.mkQ y) : x-y ∈ A := by
      apply (Submodule.Quotient.mk_eq_zero A).mp
      change A.mkQ (x-y)=0; rw [map_sub,eq,sub_self]
    have actual : CardBound T₀ (I*B^((n:ℝ)-2+η)+(D*B^j/J)*E) := by
      apply count_by_actualDifferences T₀ Z A.mkQ qbound short ep
      · rintro x ⟨hx,kx⟩ y ⟨hy,ky⟩ eq ne
        have nv : x-y ∉ vertex F := fun hv ↦ ne (congrArg Subtype.val (separate _ _ (kx.trans ky.symm) hv))
        obtain ⟨inV,kept⟩ := actualDiff x hx y hy (kernel eq) nv
        exact ⟨inV,integralDifference_mem bp.le (box hx).1 (box hy).1,kept⟩
      · rintro h ⟨ha,hb,kept⟩
        let π := U.liftQ A.mkQ (by simpa only [Submodule.ker_mkQ] using sub)
        let W := U.mkQ '' {x ∈ S | eval x (polar F h)=0}
        have part := each h ha hb kept
        have image : CardBound (π '' W) E :=
          ⟨part.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le part.1)).trans part.2⟩
        apply image.subset
        rintro _ ⟨x,⟨hx,y,hy,eq,diff⟩,rfl⟩
        have polar := smallRadical_actualPolar hom (box (vs hx)).2 (box (vs hy)).2 (singular (kernel eq))
        rw [diff] at polar
        exact ⟨U.mkQ y,⟨y,⟨vs hy,polar⟩,rfl⟩,eq.symm⟩
    have second : (D*B^j/J)*E = (D*N)*B^((n:ℝ)-2+η) := by
      dsimp only [E]
      rw [show (n:ℝ)-2+η = j+((n:ℝ)-j-2+η) by ring,Real.rpow_add bp (j:ℝ) ((n:ℝ)-j-2+η),
        Real.rpow_natCast]
      field_simp [jp.ne']
    rw [second,←add_mul] at actual
    exact actual
  have total := cardBound_of_finite_cover S cell (fun x hx ↦ ⟨_,hx,rfl⟩) single
  apply total.weaken
  rw [num,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

/-- A height bound on A pays for every transversal through its occupied box classes. -/
theorem smallRadical_boundedHeightRepresentatives (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hn : m+4≤n) (A₀ η : ℝ) (hA : 1≤A₀) (hη : 0<η) :
    ∃ c > (0:ℝ), ∀ (A : Submodule K (Vec K n)) (B : ℝ), finrank K A+m=n → 1≤B →
      planeHeight A≤A₀*B^2 → ∀ T⊆integralBox K n B, T.InjOn A.mkQ → CardBound T (c*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,hc,reps⟩ := smallRadical_quotientClasses K n m
  refine ⟨c*A₀,mul_pos hc (zero_lt_one.trans_le hA),?_⟩
  intro A B dim one height T within inj
  have maps : Set.MapsTo A.mkQ T (A.mkQ '' integralBox K n B) := fun _ hx ↦
    Set.mem_image_of_mem A.mkQ (within hx)
  have img := reps A B dim one
  have finite := Set.Finite.of_injOn maps inj img.1
  refine ⟨finite,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj img.1)).trans (img.2.trans ?_)⟩
  have power : B^(m+2) ≤ B^((n:ℝ)-2+η) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one
    have bound : (m:ℝ)+4≤n := by exact_mod_cast hn
    push_cast
    linarith
  calc
    _ ≤ c*(A₀*B^2)*B^m := by gcongr
    _ = c*A₀*B^(m+2) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power (mul_nonneg hc.le (zero_le_one.trans hA))

/-- Mark one point per original class modulo A. All remaining nonvertex
differences lie in a possibly smaller space V. The height that occurs in
the fibre estimate is the height of its short span, so it cancels against
the number of differences. The representatives are counted with the height
of A throughout. -/
theorem shortPolarClassDifferences (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n m : ℕ) (hn : m+4 ≤ n) (A₀ N η : ℝ)
    (hA : 1 ≤ A₀) (hN : 0 < N) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A V : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n))
      (keep : Vec K n → Prop), F.IsHomogeneous 3 → 1 ≤ B → shortFree F B → finrank K A+m=n →
      planeHeight A ≤ A₀*B^2 → (A : Set _) ⊆ singularCone F → V ≤ A → S ⊆ zeroBox F B →
      (∀ x ∈ S, ∀ y ∈ S, x-y ∈ A → x-y ∉ vertex F → x-y ∈ V ∧ keep (x-y)) →
      let R := (2:ℝ)^finrank ℚ K
      let U := integralBoxSpan V (R*B)
      (∀ h ∈ V, h ∈ integralBox K n (R*B) → keep h →
        CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) (N*planeHeight U*B^((n:ℝ)-finrank K U-2+η))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,hc,reps⟩ := smallRadical_boundedHeightRepresentatives K n m hn A₀ η hA hη
  obtain ⟨C,hC,count⟩ := shortPolarClassDifferences_of_injectiveSubsets lattice K n c N η hc hN
  refine ⟨C,hC,?_⟩
  intro F A V B S keep hom one free dim height singular sub box actual
  apply count F A V B S keep hom one free singular sub box _ actual
  intro T within inj
  exact reps A B dim one height T (fun _ hx ↦ (box (within hx)).1) inj

/-- Count the original representatives and all actual nonvertex
displacements in their respective minimum frames. For the remainder
it suffices to bound the image of the polar cut modulo the short span.
The constants for these two counts are uniform in A and F. -/
theorem fiveSpaceSmallRadicalPair_of_polarImages (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ N η : ℝ)
    (hA : 1 ≤ A₀) (hN : 0 < N) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)),
      F.IsHomogeneous 3 → 1 ≤ B → shortFree F B → finrank K A+6=n → planeHeight A ≤ A₀*B^2 →
      (A : Set _) ⊆ singularCone F → S ⊆ zeroBox F B →
      let R := (2:ℝ)^finrank ℚ K
      let U := integralBoxSpan A (R*B)
      (∀ h ∈ A, h ∈ integralBox K n (R*B) → h ∉ vertex F →
        CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) (N*planeHeight U*B^((n:ℝ)-finrank K U-2+η))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨C,hC,count⟩ := shortPolarClassDifferences lattice K n 6 hn A₀ N η hA hN hη
  refine ⟨C,hC,?_⟩
  intro F A B S hom one free dim height singular box
  exact count F A A B S (fun h ↦ h ∉ vertex F) hom one free dim height singular le_rfl box
    (fun _ _ _ _ ha nv ↦ ⟨ha,nv⟩)

end DimensionGrowth
