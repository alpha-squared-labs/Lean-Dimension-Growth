/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualOriginal
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormFibre
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.Funext

/-! Counting modulo the full inverse image of a binary norm plane, including the
original vertex. Short-freeness reduces an active class to a single binary conic
in the effective quotient. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The original subspace lying over an anisotropic binary direction of an
`s`-variable quotient. Its height is measured in the original coordinates. -/
def quotientNormPlane {K : Type} [Field K] {n : ℕ} (s : ℕ) (F : Poly K n)
    (D : Submodule K (Vec K n)) : Prop :=
  ∃ (G : Poly K s) (π : Vec K n →ₗ[K] Vec K s) (P : RationalAnisotropicBinaryPlane G),
    Function.Surjective π ∧ (∀ x, eval x F = eval (π x) G) ∧ D = P.direction.range.comap π

/-- The full original subspace is unchanged upon passing to any other full
coordinate presentation of the same effective quotient. -/
theorem quotientNormPlane_in_frame {K : Type} [Field K] [CharZero K] {n s : ℕ}
    {F : Poly K n} {D : Submodule K (Vec K n)} (rank : effective F = s) (model : quotientNormPlane s F D)
    {G : Poly K s} (L : Vec K n →ₗ[K] Vec K s) (onto : Function.Surjective L)
    (values : ∀ x, eval x F = eval (L x) G) :
    ∃ P : RationalAnisotropicBinaryPlane G, D = P.direction.range.comap L := by
  obtain ⟨G₀,π,Q,sur,read,rfl⟩ := model
  have orig := surjectiveQuotient_vertex_of_effective π sur G₀
    (MvPolynomial.funext fun x ↦ (read x).trans (eval_linearPullback π x G₀).symm) rank
  have next := surjectiveQuotient_vertex_of_effective L onto G
    (MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm) rank
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have restore (y) : L (J y)=y := LinearMap.congr_fun right y
  let T := π.comp J
  have factor (x) : T (L x) = π x := by
    have hz : J (L x)-x ∈ L.ker := by change L (J (L x)-x)=0; rw [map_sub,restore,sub_self]
    have same : L.ker=π.ker := SetLike.coe_injective (next.symm.trans orig)
    have hz' : J (L x)-x ∈ π.ker := same ▸ hz
    exact sub_eq_zero.mp ((map_sub π _ _).symm.trans hz')
  have full : Function.Surjective T := fun y ↦ by
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨L x,factor x⟩
  let e := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr full,full⟩
  have coords (x) : eval x G = eval (e x) G₀ := (restore x ▸ (values (J x)).symm).trans (read (J x))
  let P := Q.pullback e.toLinearMap e.symm.toLinearMap e.apply_symm_apply coords
  refine ⟨P,?_⟩
  ext x
  change (∃ w, Q.direction w = π x) ↔ ∃ w, e.symm (Q.direction w) = L x
  constructor
  · rintro ⟨w,eq⟩
    exact ⟨w,e.injective ((e.apply_symm_apply _).trans (eq.trans (factor x).symm))⟩
  rintro ⟨w,eq⟩
  exact ⟨w,(e.apply_symm_apply _).symm.trans ((congrArg e eq).trans (factor x))⟩

/-- A nonsplit nonzero base residual supplies an actual full inverse image of a
binary norm plane in the original field. -/
theorem singleLine_nonzeroResidual_quotientNormPlane {K : Type} [Field K] [CharZero K] {n f : ℕ}
    {F : Poly K n} (geo : geoForm 3 F) (model : geomNormal F 4 f NormalForms.singleLineNonzeroResidual)
    (nonsplit : ¬ ∃ H : NormalForms K 4 f, H.hasModel F ∧ H.geometricModel.singleLineNonzeroResidual) :
    ∃ D, quotientNormPlane (f+4) F D := by
  have rank : effective F = f+4 := by
    obtain ⟨M,form,data⟩ := model
    exact genericallyFiniteNormal_effective geo.1 M form data.2.1
  obtain ⟨G,⟨_,shape⟩,L,sur,values⟩ :=
    (geomNormal_effectivePresentation NormalForms.singleLineNonzeroResidual F).mp ⟨rank,model⟩
  have result := singleLine_nonzeroResidual_groundAlternative (surjectiveQuotient_geoForm L sur geo values) shape
  have forbid : ¬ ∃ H : NormalForms K 4 f, H.hasModel G ∧ H.geometricModel.singleLineNonzeroResidual := by
    rintro ⟨H,⟨R,onto,read⟩,data⟩
    exact nonsplit ⟨H,⟨R.comp L,onto.comp sur,fun x ↦ (values x).trans (read (L x))⟩,data⟩
  obtain ⟨P⟩ := result.resolve_left forbid
  exact ⟨_,G,L,P,sur,values,rfl⟩

/-- Any original subspace U of the full inverse image has at most
`O(H(U) R^m)` occupied classes, for m its codimension. Original
vertex directions cost no points within an active class under short-freeness. -/
theorem quotientNormPlane_subspace_zeroBox (K : Type) [Field K] [NumberField K] (n s m : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D U : Submodule K (Vec K n)) (R : ℝ), geoForm 3 F →
      effective F=s → quotientNormPlane s F D → U≤D → finrank K U+m=n → 2≤R → coeffHeight F≤R →
      shortFree F ((2:ℝ)^finrank ℚ K*R) →
      CardBound (zeroBox F R) (C*(R^((n:ℝ)-2)+planeHeight U*R^((m:ℝ)+η))) := by
  classical
  obtain ⟨P,pp,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨Q,pq,classes⟩ := smallRadical_quotientClasses K n m
  obtain ⟨a,one,fibres⟩ := RationalAnisotropicBinaryPlane.activeFibre_boxCount K (η/2) (by linarith)
  obtain ⟨A,hA,frames⟩ := quotientMonomials K n s
  have pa := zero_lt_one.trans_le one
  have pA := zero_lt_one.trans hA
  let C := a*(A^2)^(η/2)
  have pc : 0<C := by dsimp only [C]; positivity
  refine ⟨P+Q*C,by positivity,?_⟩
  intro F D U R geo rank model sub dim two height free
  have unit : 1≤R := by linarith
  have pr := zero_lt_one.trans_le unit
  obtain ⟨G,w,L,onto,values,weights,_,box⟩ := frames F geo rank
  obtain ⟨W,deq⟩ := quotientNormPlane_in_frame rank model L onto values
  have vtx := surjectiveQuotient_vertex_of_effective L onto G
    (MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm) rank
  have inj : (zeroBox F R).InjOn L := by
    intro x hx y hy eq
    apply sub_eq_zero.mp (free _ ⟨?_,integralDifference_mem pr.le hx.1 hy.1⟩)
    rw [vtx]; change L (x-y)=0; rw [map_sub,eq,sub_self]
  let S := A^2*R^2
  have ss : 2≤S := two.trans (by
    calc R ≤ 1*R^2 := by nlinarith
         _ ≤ S := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg R))
  have boxG : Set.MapsTo L (zeroBox F R) (zeroBox G S) := by
    intro x hx
    have data := box R unit (Set.mem_image_of_mem L hx.1)
    refine ⟨⟨fun i ↦ (data i).1,fun i v ↦ ((data i).2 v).trans ?_⟩,(values x).symm.trans hx.2⟩
    have hf : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
    have aw := Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le hA.le hf) (weights.1 i).2
    rw [Real.rpow_one] at aw
    calc A*R*(A*coeffHeight F)^(w i) ≤ A*R*(A*coeffHeight F) := by gcongr
         _ ≤ A*R*(A*R) := by gcongr
         _ = S := by dsimp only [S]; ring
  let c := W.coefficient.comp L
  have ac : c≠0 := fun zero ↦ W.active (LinearMap.ext fun y ↦ by
    obtain ⟨x,rfl⟩ := onto y
    exact LinearMap.congr_fun zero x)
  have hd : finrank K c.ker+1=n := by simpa only [finrank_fin_fun] using Dual.finrank_ker_add_one_of_ne_zero ac
  let central := {x ∈ zeroBox F R | x ∈ c.ker}
  let outside := {x ∈ zeroBox F R | x ∉ c.ker}
  have centralBound : CardBound central (P*R^((n:ℝ)-2)) := cut F c.ker R geo hd unit
  have indices := (classes U R dim unit).subset (Set.image_mono (show outside ⊆ integralBox K n R from fun _ h ↦ h.1.1))
  let fibre (b : U.mkQ '' outside) := {x ∈ outside | U.mkQ x = b.val}
  have each (b : U.mkQ '' outside) : CardBound (fibre b) (C*R^η) := by
    obtain ⟨y,hy,over⟩ := b.property
    have bound := fibres W (L y) S ss hy.2
    have maps : Set.MapsTo L (fibre b) {z ∈ zeroBox G S | z-L y ∈ W.direction.range} := by
      rintro x ⟨hx,eq⟩
      refine ⟨boxG hx.1,?_⟩
      have diff : x-y ∈ D := sub <| (Submodule.Quotient.mk_eq_zero U).mp (show U.mkQ (x-y)=0 by rw [map_sub,eq,over,sub_self])
      rw [deq] at diff
      simpa only [Submodule.mem_comap,map_sub] using diff
    have key := inj.mono (show fibre b ⊆ zeroBox F R from fun _ h ↦ h.1.1)
    refine ⟨Set.Finite.of_injOn maps key bound.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn L maps key bound.1)).trans (bound.2.trans_eq ?_)⟩
    dsimp only [S,C]
    rw [Real.mul_rpow (sq_nonneg A) (sq_nonneg R),←Real.rpow_natCast R 2,←Real.rpow_mul pr.le]
    push_cast; rw [show (2:ℝ)*(η/2)=η by ring]; ring
  have rest := cardBound_of_set_cover indices outside fibre (fun x hx ↦ ⟨⟨U.mkQ x,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  have total := (centralBound.union rest).subset (show zeroBox F R ⊆ central ∪ outside from
    fun x hx ↦ by by_cases h : x∈c.ker; exact Or.inl ⟨hx,h⟩; exact Or.inr ⟨hx,h⟩)
  apply total.weaken
  have power : R^m*R^η = R^((m:ℝ)+η) := by rw [←Real.rpow_natCast R m,←Real.rpow_add pr]
  have hp : 0 < planeHeight U := Height.mulHeight_pos _
  calc
    _ = P*R^((n:ℝ)-2)+Q*C*(planeHeight U*R^((m:ℝ)+η)) := by rw [←power]; ring
    _ ≤ _ := by nlinarith only [mul_nonneg pp.le (mul_nonneg hp.le (Real.rpow_nonneg pr.le ((m:ℝ)+η))),
                                 mul_nonneg (mul_nonneg pq.le pc.le) (Real.rpow_nonneg pr.le ((n:ℝ)-2))]

theorem quotientNormPlane_finrank {K : Type} [Field K] {n s : ℕ} {F : Poly K n}
    {D : Submodule K (Vec K n)} (model : quotientNormPlane s F D) : finrank K D+s=n+2 := by
  obtain ⟨G,L,W,onto,_,rfl⟩ := model
  have wd : finrank K W.direction.range = 2 := (W.direction.finrank_range_of_inj W.injective).trans (finrank_fin_fun K)
  have kernel := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at kernel
  rw [←quotientComap_finrank L onto,wd]; omega

/-- The full inverse image has codimension exactly `s−2`. -/
theorem quotientNormPlane_zeroBox (K : Type) [Field K] [NumberField K] (n s : ℕ) (hs : 2≤s) (η : ℝ) (hη : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (R : ℝ), geoForm 3 F →
      effective F=s → quotientNormPlane s F D → 2≤R → coeffHeight F≤R →
      shortFree F ((2:ℝ)^finrank ℚ K*R) →
      CardBound (zeroBox F R) (C*(R^((n:ℝ)-2)+planeHeight D*R^((s:ℝ)-2+η))) := by
  obtain ⟨C,pc,count⟩ := quotientNormPlane_subspace_zeroBox K n s (s-2) η hη
  refine ⟨C,pc,?_⟩
  intro F D R geo rank model two coeff free
  have size := quotientNormPlane_finrank model
  simpa only [Nat.cast_sub hs,Nat.cast_ofNat] using
    count F D D R geo rank model le_rfl (by omega) two coeff free

/-- Any original r-dimensional subspace of the full inverse image suffices
when its Plücker height is at most `J B^(r−2)`. Both the rank and the subspace
may depend on the equation and on the counting height. -/
theorem quotientNormPlane_smallSubspaceHeight (K : Type) [Field K] [NumberField K] (n s : ℕ)
    [Nonempty (Fin n)] (J : ℝ) (hJ : 1≤J) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=s ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ D U, quotientNormPlane s F D ∧ U≤D ∧ 2≤finrank K U ∧ planeHeight U≤J*B^(finrank K U-2)) := by
  classical
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨k,one,project⟩ := projectiveBoxInCoordinates I
  let d := (2:ℝ)^finrank ℚ K
  have du : 1≤d := one_le_pow₀ (by norm_num)
  have pk := zero_lt_one.trans_le one
  refine ⟨d*k,one_le_mul_of_one_le_of_one_le du one,?_⟩
  intro η he
  choose C pc box using fun m : Fin (n+1) ↦ quotientNormPlane_subspace_zeroBox K n s m η he
  let T := 1+∑ m,C m
  have pt : 0<T := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ (pc i).le)
  have major (m : Fin (n+1)) : C m≤T := (Finset.single_le_sum (fun i _ ↦ (pc i).le) (Finset.mem_univ m)).trans
    (le_add_of_nonneg_left zero_le_one)
  have pj := zero_lt_one.trans_le hJ
  refine ⟨T*(1+J)*k^((n:ℝ)-2+η),by positivity,?_⟩
  rintro F geo B two ⟨rank,coeff,free,D,U,model,sub,rankU,height⟩
  let R := k*B
  have ub : 1≤B := by linarith
  have pb := zero_lt_one.trans_le ub
  have br : B≤R := le_mul_of_one_le_left pb.le one
  have ur := ub.trans br
  have pr := zero_lt_one.trans_le ur
  have proj := project F geo.1 B ub
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at proj
  have dimU : finrank K U≤n := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
  let m : Fin (n+1) := ⟨n-finrank K U,by omega⟩
  have size : finrank K U+m.val=n := by change finrank K U+(n-finrank K U)=n; omega
  have cnt := box m F D U R geo rank model sub size (two.trans br) (coeff.trans br) (by simpa only [d,R,mul_assoc] using free)
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (cnt.2.trans ?_)⟩
  have power : R^(finrank K U-2)*R^((m.val:ℝ)+η) = R^((n:ℝ)-2+η) := by
    rw [←Real.rpow_natCast R (finrank K U-2),←Real.rpow_add pr,Nat.cast_sub rankU,Nat.cast_ofNat]
    congr 1
    have h : (finrank K U:ℝ)+(m.val:ℝ)=n := by exact_mod_cast size
    linarith
  calc
    _ ≤ C m*(R^((n:ℝ)-2+η)+J*R^(finrank K U-2)*R^((m.val:ℝ)+η)) := by
      apply mul_le_mul_of_nonneg_left _ (pc m).le
      apply add_le_add (Real.rpow_le_rpow_of_exponent_le ur (by linarith))
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg pr.le _)
      exact height.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pb.le br _) pj.le)
    _ = C m*(1+J)*R^((n:ℝ)-2+η) := by rw [mul_assoc J, power]; ring
    _ ≤ T*(1+J)*R^((n:ℝ)-2+η) := by gcongr; exact major m
    _ = _ := by dsimp only [R]; rw [Real.mul_rpow pk.le pb.le]; ring

/-- The original vertex dimension pays for an equally large power of the
Plücker height of the full inverse image. The short-freeness scale is uniform in
the equation, the plane and the epsilon of the target estimate. -/
theorem quotientNormPlane_smallHeight (K : Type) [Field K] [NumberField K] (n s : ℕ)
    [Nonempty (Fin n)] (J : ℝ) (hJ : 1≤J) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=s ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ D, quotientNormPlane s F D ∧ planeHeight D≤J*B^(n-s)) := by
  obtain ⟨M,one,count⟩ := quotientNormPlane_smallSubspaceHeight K n s J hJ
  refine ⟨M,one,?_⟩
  intro ε pos
  obtain ⟨C,pc,points⟩ := count ε pos
  refine ⟨C,pc,?_⟩
  rintro F geo B two ⟨rank,coeff,free,D,model,height⟩
  have size := quotientNormPlane_finrank model
  have hn := rank ▸ effective_le_variables F
  exact points F geo B two ⟨rank,coeff,free,D,D,model,le_rfl,by omega,(show finrank K D-2=n-s by omega) ▸ height⟩

end DimensionGrowth
