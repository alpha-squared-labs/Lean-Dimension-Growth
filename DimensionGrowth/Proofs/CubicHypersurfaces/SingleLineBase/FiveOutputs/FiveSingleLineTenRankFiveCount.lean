/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenPencilClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenPolarSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenWeightRemaining
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.GroupTheory.CosetCover
import Mathlib.Algebra.MvPolynomial.Funext

/-! Original-field counting for every three-heavy ten-coordinate frame
with a rank-five polar. The remaining moving net has maximal rank three or four. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def directionPolarNet {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (S : Submodule K (Vec K n)) : Submodule K (Poly K n) :=
  ((Fintype.linearCombination K fun i ↦ pderiv i F).comp S.subtype).range

/-- A finite cover of the low-rank members by pencils counts all occupied
classes by enclosing their entire difference span in one pencil. -/
theorem tenCoveredPolarNet_zeroBox (K : Type) [Field K] [NumberField K] (D η : ℝ) (du : 1≤D) (ep : 0<η) :
    ∃ C>0,∀ (F : Poly K 10) (S : Submodule K (Vec K 10)) (B : ℝ),geoForm 3 F → singularCodim F 3 →
      2≤B → coeffHeight F≤B → shortFree F ((2:ℝ)^finrank ℚ K*B) → finrank K S=4 →
      planeHeight S≤D*B^2 → (S:Set _)⊆singularCone F → kernelSpace F≤S →
      lowPolarPencilCover (directionPolarNet F S) → CardBound (zeroBox F B) (C*B^((10:ℝ)-2+η)) := by
  classical
  obtain ⟨c,cp,count⟩ := tenPolarPencil_classCount K D η du ep
  obtain ⟨g,gp,regular⟩ := regularPolarClass_count K 10 η ep
  refine ⟨g+7*c,by positivity,?_⟩
  rintro F S B geo cod two height free dim price sing inside covered
  let L := Fintype.linearCombination K fun i ↦ pderiv i F
  let f := L.comp S.subtype
  let W := f.range
  change lowPolarPencilCover W at covered
  obtain ⟨E,card,ranks,cover⟩ := covered
  let V (e : Submodule K W) := (e.comap f.rangeRestrict).map S.subtype
  have mem (e : Submodule K W) (v : S) : v.val∈V e ↔ f.rangeRestrict v∈e := by
    constructor
    · rintro ⟨z,hz,eq⟩;exact (show z=v from Subtype.ext eq) ▸ hz
    · intro hz;exact ⟨v,hz,rfl⟩
  have sub (e : Submodule K W) : V e≤S := by rintro _ ⟨z,_,rfl⟩;exact z.property
  have vertex (e : Submodule K W) : kernelSpace F≤V e := by
    intro x hx
    apply (mem e ⟨x,inside hx⟩).mpr
    have z : f.rangeRestrict ⟨x,inside hx⟩=0 := Subtype.ext (by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq] at hx;exact hx)
    rw [z];exact e.zero_mem
  have size (e) (he : e∈E) : directionalRank F (V e)≤2 := by
    have eq : (V e).map L=Submodule.span K ((polar F) '' (V e:Set _)) := by
      exact (by simpa only [Submodule.span_eq] using (Submodule.map_span L (V e:Set _)) :
        (V e).map L=Submodule.span K (L '' (V e:Set _)))
    have inc : (V e).map L≤e.map W.subtype := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨f.rangeRestrict ⟨x,sub e hx⟩,(mem e _).mp hx,rfl⟩
    rw [directionalRank,←eq]
    exact (Submodule.finrank_mono inc).trans ((Submodule.finrank_map_subtype_eq ..).le.trans (ranks e he))
  let X := zeroBox F B
  let Y := {x∈X | ∃ e∈E,x∈polarClassPointsIn S (V e) X}
  have bad : CardBound Y (7*(c*B^((10:ℝ)-2+η))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Submodule K W))) (a:=7)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset];exact_mod_cast card⟩ Y (fun e ↦ polarClassPointsIn S (V e.val) X)
    · rintro x ⟨_,e,he,hx⟩;exact ⟨⟨e,he⟩,hx⟩
    · exact mul_nonneg cp.le (Real.rpow_nonneg (by linarith) _)
    · intro e;exact count F S (V e.val) B geo cod two height free dim price sing (sub _) (vertex _) (size _ e.property)
  have all := ((regular F S B X geo.1 sing two Set.Subset.rfl).union bad).subset (S:=X) (by
    intro x hx
    by_cases active : x∈regularPolarClassPoints F S X
    · exact Or.inl active
    let P := quotientFibreSpan S X x
    have inc : P≤S := Submodule.span_le.mpr (by
      rintro _ ⟨z,⟨_,same⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ z x).trans (sub_eq_zero.mpr same)))
    have union : ⋃ e : E, (((V e.val).comap P.subtype : Submodule K P):Set P) = Set.univ :=
      Set.eq_univ_of_forall (fun z ↦ by
        have low : (hessian F z.val).rank≤2 := by
          by_contra! hi;exact active ⟨hx,z.val,z.property,hi⟩
        let v : S := ⟨z.val,inc z.property⟩
        let p := f.rangeRestrict v
        have bound : effective p.val≤2 := by
          change effective (polar F z.val)≤2
          rw [←quadricHessian_rank_effective (cubicPolar_homogeneous geo.1 _)]
          exact (cubicHessianMap_apply geo.1 z.val).symm ▸ low
        obtain ⟨e,he,hit⟩ := cover p bound
        exact Set.mem_iUnion.mpr ⟨⟨e,he⟩,(mem e v).mpr hit⟩)
    obtain ⟨e,top⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ union
    refine Or.inr ⟨hx,e.val,e.property,hx,?_⟩
    intro z hz
    exact (show (⟨z,hz⟩:P)∈(V e.val).comap P.subtype from top ▸ Submodule.mem_top))
  exact all.weaken (by rw [add_mul,mul_assoc];norm_num only [Nat.cast_ofNat,le_refl])

/-- A rank-five member gives the required cover over the original field. -/
theorem tenRankFivePolarNet_zeroBox (K : Type) [Field K] [NumberField K] (D η : ℝ) (du : 1≤D) (ep : 0<η) :
    ∃ C>0,∀ (F : Poly K 10) (S : Submodule K (Vec K 10)) (B : ℝ),geoForm 3 F → singularCodim F 3 →
      2≤B → coeffHeight F≤B → shortFree F ((2:ℝ)^finrank ℚ K*B) → finrank K S=4 →
      planeHeight S≤D*B^2 → (S:Set _)⊆singularCone F → kernelSpace F≤S → directionalRank F S=3 →
      (∃ v∈S,5≤(hessian F v).rank) → CardBound (zeroBox F B) (C*B^((10:ℝ)-2+η)) := by
  obtain ⟨C,cp,count⟩ := tenCoveredPolarNet_zeroBox K D η du ep
  refine ⟨C,cp,?_⟩
  rintro F S B geo cod two height free dim price sing inside rank ⟨h,hh,high⟩
  apply count F S B geo cod two height free dim price sing inside
  let L := Fintype.linearCombination K fun i ↦ pderiv i F
  let f := L.comp S.subtype
  let W := f.range
  have im : S.map L=Submodule.span K ((polar F) '' (S:Set _)) := by
    exact (by simpa only [Submodule.span_eq] using (Submodule.map_span L (S:Set _)) :
      S.map L=Submodule.span K (L '' (S:Set _)))
  have wr : finrank K W=3 := by
    change finrank K (L.comp S.subtype).range=3
    rw [LinearMap.range_comp,S.range_subtype,im];exact rank
  have quad (q) (hq : q∈W) : q.IsHomogeneous 2 := by
    obtain ⟨v,rfl⟩ := hq
    exact cubicPolar_homogeneous geo.1 v.val
  have hq : 5≤effective (polar F h) := by
    rw [←quadricHessian_rank_effective (cubicPolar_homogeneous geo.1 h)]
    exact (cubicHessianMap_apply geo.1 h).symm ▸ high
  exact rankFiveNet_lowPencils W wr quad ⟨_,⟨⟨h,hh⟩,rfl⟩,hq⟩

@[expose] def tenThreeHeavyNetFrame {K : Type} [Field K] [NumberField K] (F : Poly K 10) (A : ℝ)
    (test : Submodule K (Vec K 10) → Prop) : Prop :=
  ∃ (G : Poly K 9) (w : Vec ℝ 9) (L : Vec K 10 →ₗ[K] Vec K 9),Function.Surjective L ∧
    (∀ x,eval x F=eval (L x) G) ∧ normalWeights G w ∧
    (∀ b≥(1:ℝ),L '' integralBox K 10 b⊆rectBox (fun i ↦ A*b*(A*coeffHeight F)^(w i))) ∧
    let u := w ∘ Tuple.sort w
    u 0+2*u 5≤1 ∧ 1<u 0+2*u 6 ∧ test (sortedRows L w 6 (by decide)).ker

@[expose] def tenThreeHeavyRankFiveFrame {K : Type} [Field K] [NumberField K] (F : Poly K 10) (A : ℝ) : Prop :=
  tenThreeHeavyNetFrame F A (fun S ↦ ∃ h∈S,5≤(hessian F h).rank)

theorem fiveSingleLineTen_netThreeHeavy (K : Type) [Field K] [NumberField K] (A : ℝ) (au : 1≤A)
    (test : Poly K 10 → Submodule K (Vec K 10) → Prop)
    (input : ∀ D η : ℝ,1≤D → 0<η → ∃ C>0,∀ (F : Poly K 10) (S : Submodule K (Vec K 10)) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B → shortFree F ((2:ℝ)^finrank ℚ K*B) →
      finrank K S=4 → planeHeight S≤D*B^2 → (S:Set _)⊆singularCone F → kernelSpace F≤S → directionalRank F S=3 →
      test F S → CardBound (zeroBox F B) (C*B^((10:ℝ)-2+η))) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ tenThreeHeavyNetFrame F A (test F)) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨N,nu,transfer⟩ := projectiveBoxInCoordinates I
  obtain ⟨D,du,rows⟩ := sortedRows_ker_price K 10 9 6 (by decide) A (5/2) au (by norm_num)
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  refine ⟨R*N,one_le_mul_of_one_le_of_one_le ro nu,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := input D ε du ep
  have np := zero_lt_one.trans_le nu
  refine ⟨C*N^((10:ℝ)-2+ε),by positivity,?_⟩
  rintro F geo B two ⟨cod,eff,upper,free,G,w,L,sur,values,weights,box,light,heavy,hit⟩
  let S := (sortedRows L w 6 (by decide)).ker
  obtain ⟨dim,price⟩ := rows F L w sur box (elevenThreeHeavy_prefixCost (weights.1 _).1 light)
  have sd : finrank K S=4 := by change finrank K S+6=10 at dim;omega
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have vertex := surjectiveQuotient_vertex_of_effective L sur G eq eff
  have inside : kernelSpace F≤S := by
    rw [kernelSpace,vertex,Submodule.span_eq]
    intro x hx;funext i;change L x _=0;rw [LinearMap.mem_ker.mp hx];rfl
  have pd := smallRadical_polarRank F S inside
  have vd : effective F+finrank K (kernelSpace F)=10 := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have grow := le_mul_of_one_le_left bp.le nu
  have money : (coeffHeight F)^(5/2:ℝ)≤(N*B)^2 := calc
    _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper (by norm_num)
    _ ≤ B^2 := by rw [←Real.rpow_mul bp.le,←Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ bp.le grow 2
  have height := upper.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)≤1)).trans_eq
    (Real.rpow_one B))
  have bound := count F S (N*B) geo cod (two.trans grow) (height.trans grow) (by simpa [R,mul_assoc] using free)
    sd (price.trans (mul_le_mul_of_nonneg_left money (zero_le_one.trans du)))
    (nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo values weights heavy) inside (by omega) hit
  have points := transfer F geo.1 B bo
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (bound.2.trans_eq (by
    rw [Real.mul_rpow np.le bp.le,←mul_assoc];norm_num only [Nat.cast_ofNat]))⟩

theorem fiveSingleLineTen_rankFiveThreeHeavy (K : Type) [Field K] [NumberField K] (A : ℝ) (au : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ tenThreeHeavyRankFiveFrame F A) :=
  fiveSingleLineTen_netThreeHeavy K A au _ (tenRankFivePolarNet_zeroBox K)

@[expose] def fiveSingleLineTenRankFourRemaining (K : Type) [Field K] [NumberField K] (A D M : ℝ) : Family K 10 :=
  fun F B ↦ fiveSingleLineTenWeightRemaining K A D M F B ∧ ¬tenThreeHeavyRankFiveFrame F A

theorem fiveSingleLineFinite_ten_iff_rankFourRemaining (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenRankFourRemaining K A D M) := by
  rw [fiveSingleLineFinite_ten_iff_weightRemaining]
  constructor
  · intro all A au D du
    obtain ⟨M,mu,c⟩ := all A au D du
    exact ⟨M,mu,c.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A au D du
  obtain ⟨T,tu,project⟩ := fiveSingleLineTen_rankFiveThreeHeavy K A au
  obtain ⟨R,_,rest⟩ := all A au D du
  refine ⟨max T R,tu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (project.union rest) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨⟨⟨⟨cod,model,lower,upper,free,four⟩,five,cuts,frames⟩,mixed⟩,ternary⟩,weights⟩
  have shrink {r : ℝ} (small : r≤max T R) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small (by linarith))⟩
  apply count F geo B two
  by_cases high : tenThreeHeavyRankFiveFrame F A
  · obtain ⟨Q,forms,_,gen,_,_⟩ := (show singleLineRankOneModel 5 F from model)
    exact Or.inl ⟨cod,genericallyFiniteNormal_effective geo.1 Q forms gen,upper.le,shrink (le_max_left ..),high⟩
  exact Or.inr ⟨⟨⟨⟨⟨⟨cod,model,lower,upper,shrink (le_max_right ..),four⟩,five,cuts,frames⟩,mixed⟩,ternary⟩,weights⟩,high⟩

end DimensionGrowth
