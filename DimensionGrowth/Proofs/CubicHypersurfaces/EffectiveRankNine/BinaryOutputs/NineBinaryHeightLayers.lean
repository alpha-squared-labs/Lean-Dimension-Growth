/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryUniformSlice
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates

/-! Costs in a single pair of source and normal height ranges for the
complete binary block. The four middle coordinates may occupy any
finite set; no common enlarged middle width is used. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

private theorem heavyFibre {K : Type} [Field K] [NumberField K] : ∃ c>(0:ℝ),
    ∀ W J : ℝ,1≤W → 1≤J → ∀ (u : Vec K 3) (Z : Set (Vec K 3)),u≠0 → J≤Height.mulHeight u →
      (∀ h∈Z,h∈integralBox K 3 W) → (∀ h∈Z,∀ z∈Z,u ⬝ᵥ (h-z)=0) → CardBound Z (c*(W+W^2/J)) := by
  classical
  obtain ⟨c,hc,planes⟩ := subspaceBox_height_count K 3
  have cp := zero_lt_one.trans_le hc
  refine ⟨c,cp,?_⟩
  intro W J hw hj u Z nu lower finiteWidth plane
  have pj := zero_lt_one.trans_le hj
  by_cases nonempty : Z.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    let H := (dotProductEquiv K _ u).ker
    have r := (dotProductEquiv K _ u).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nu)
    rw [finrank_fin_fun] at r
    have rk : finrank K H=1+1 := by dsimp only [H]; omega
    have hH : J≤planeHeight H := (planeHeight_dotKernel _ nu).symm ▸ lower
    have box := planes H 1 rk z W hw
    simp only [pow_one,Nat.reduceAdd] at box
    apply (box.weaken (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left (sq_nonneg _) pj hH)) cp.le)).subset
    exact fun h hh ↦ ⟨plane h hh z hz,finiteWidth h hh⟩
  rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
  exact ⟨Set.finite_empty,by simp; positivity⟩

private theorem lineFibre {K : Type} [Field K] [NumberField K] : ∃ c>(0:ℝ),
    ∀ U T : ℝ,1≤T → T≤U → ∀ s : Point K 2,T≤s.mulHeight →
      CardBound ((K ∙ s.rep : Set (Vec K 2)) ∩ integralBox K 2 U) (c*U/T) := by
  obtain ⟨c,hc,count⟩ := subspaceBox_height_count K 2
  refine ⟨2*c,by positivity,?_⟩
  intro U T unit size s lo
  have t0 := zero_lt_one.trans_le unit
  have low : T≤planeHeight (K ∙ s.rep) := (planeHeight_pointSpan s).symm ▸ lo
  have bound := count (K ∙ s.rep) 0 (finrank_span_singleton s.rep_ne_zero) 0 U (unit.trans size)
  apply (bound.weaken ?_).subset
  · intro x hx
    exact ⟨by change x-0∈K ∙ s.rep; simpa using hx.1,hx.2⟩
  · simp only [pow_zero,Nat.zero_add,pow_one]
    have less := div_le_div_of_nonneg_left (t0.trans_le size).le t0 low
    have avoid := (one_le_div t0).mpr size
    calc c*(1+U/planeHeight (K ∙ s.rep)) ≤ c*(U/T+U/T) :=
           mul_le_mul_of_nonneg_left (add_le_add avoid less) (by linarith)
         _ = _ := by ring

private theorem nested {α β : Type} {S : Set α} (Y : α → Set β) {s t : ℝ}
    (outer : CardBound S s) (ht : 0≤t) (inner : ∀ a∈S,CardBound (Y a) t) :
    CardBound {z : α×β | z.1∈S ∧ z.2∈Y z.1} (s*t) := by
  apply cardBound_of_set_cover outer _ (fun a ↦ Prod.mk a.val '' Y a.val) _ ht
  · intro a
    obtain ⟨finite,cap⟩ := inner a.val a.property
    exact ⟨finite.image _,(Nat.cast_le.mpr (Set.ncard_image_le finite)).trans cap⟩
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨⟨a,ha⟩,b,hb,rfl⟩

/-- Count all the cubic solutions in the actual two-by-four-by-three
blocks in a single pair of height ranges. The middle count is linear in
the cardinality bound `M`, and the heavy part uses an affine two-plane. -/
theorem nineBinary_directionLayer (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)) (Q : Fin 3 → Poly K 2),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) →
      (∀ i,rename (fun j : Fin 2 ↦ σ (j.castAdd 7)) (Q i)=pderiv (σ (Fin.natAdd 6 i)) G) →
      (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q → ∀ (U W T J M : ℝ) (V : Set (Vec K 4)),
      1≤T → T≤U → 1≤W → 1≤J → 0≤M → CardBound V M →
      CardBound {z : Vec K 2 × Vec K 4 × Vec K 3 | z.1∈integralBox K 2 U ∧ z.2.1∈V ∧
        z.2.2∈integralBox K 3 W ∧ eval (nineBinaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ z.1≠0 ∧
        T≤Height.mulHeight z.1 ∧ Height.mulHeight z.1≤2*T ∧
        J≤Height.mulHeight (fun i ↦ eval z.1 (Q i)) ∧ Height.mulHeight (fun i ↦ eval z.1 (Q i))≤2*J}
      (C*min (T^2) (J^(1+1/100:ℝ))*(U/T)*M*(W+W^2/J)) := by
  classical
  obtain ⟨a,pa,lines⟩ := lineFibre (K:=K)
  obtain ⟨c,pc,planes⟩ := heavyFibre (K:=K)
  obtain ⟨d,pd,pairs⟩ := threeBinary_directionPairCount pub K (by norm_num : 0<(1/100:ℝ))
  refine ⟨d*a*c,by positivity,?_⟩
  intro G w σ Q hom weights high output quad ind U W T J M V t1 tu w1 j1 m0 width
  have uPos := (zero_lt_one.trans_le t1).trans_le tu
  let H (t : Vec K 2) (i : Fin 3) := eval t (Q i)
  let Z (t : Vec K 2) (v : Vec K 4) := {h : Vec K 3 | h∈integralBox K 3 W ∧
    eval (nineBinaryCoordinates σ t v h) G=0 ∧ t≠0 ∧ J≤Height.mulHeight (H t)}
  have fibre (t : Vec K 2) (v : Vec K 4) : CardBound (Z t v) (c*(W+W^2/J)) := by
    by_cases nonempty : (Z t v).Nonempty
    · obtain ⟨h,hh⟩ := nonempty
      have nu : H t≠0 := fun eq ↦ hh.2.2.1 (((binaryQuadricBasis_projective Q quad ind).2.1 t).mp eq)
      apply planes W J w1 j1 (H t) (Z t v) nu hh.2.2.2 (fun _ i ↦ i.1)
      intro x hx y hy
      have line := nineBinaryCoordinates_difference hom weights σ high Q output t v x y
      rw [hx.2.1,hy.2.1,sub_zero] at line
      exact line.symm
    rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  let I := binaryQuadricDirectionPairs Q T J
  let slices (i : I) := {z : Vec K 2 × Vec K 4 × Vec K 3 | z.1∈(K ∙ i.val.1.rep : Set _) ∩ integralBox K 2 U ∧
    z.2.1∈V ∧ z.2.2∈Z z.1 z.2.1}
  have one (i : I) : CardBound (slices i) ((a*U/T)*(M*(c*(W+W^2/J)))) :=
    nested _ (lines U T t1 tu i.val.1 i.property.1) (by positivity) (fun t _ ↦
      nested _ width (by positivity) (fun v _ ↦ fibre t v))
  have bound := cardBound_of_set_cover (pairs Q quad ind T J t1 j1) {z | ∃ i : I,z∈slices i} slices
    (fun _ hz ↦ hz) (by positivity) one
  apply (bound.weaken (le_of_eq (by ring))).subset
  rintro ⟨t,v,h⟩ ⟨tl,vm,hh,on,nt,lo,hi,low,up⟩
  have nf : H t≠0 := fun eq ↦ nt (((binaryQuadricBasis_projective Q quad ind).2.1 t).mp eq)
  let s := Projectivization.mk K t nt
  let p := Projectivization.mk K (H t) nf
  obtain ⟨b,bs⟩ := Projectivization.exists_smul_eq_mk_rep K t nt
  obtain ⟨a,ap⟩ := Projectivization.exists_smul_eq_mk_rep K (H t) nf
  change (b:K) • t=s.rep at bs
  change (a:K) • H t=p.rep at ap
  have sh : s.mulHeight=Height.mulHeight t := Projectivization.mulHeight_mk _
  have ph : p.mulHeight=Height.mulHeight (H t) := Projectivization.mulHeight_mk _
  have pair : (s,p)∈I := by
    refine ⟨sh.symm ▸ lo,sh.symm ▸ hi,ph.symm ▸ low,ph.symm ▸ up,(b:K)^2/(a:K),div_ne_zero (pow_ne_zero _ b.ne_zero) a.ne_zero,?_⟩
    funext i
    rw [← bs,← ap,(quad i).eval_smul,smul_smul,div_mul_cancel₀ _ a.ne_zero]
    rfl
  exact ⟨⟨(s,p),pair⟩,⟨Submodule.mem_span_singleton.mpr ⟨(b:K)⁻¹,by rw [← bs,inv_smul_smul₀ b.ne_zero]⟩,tl⟩,
    vm,hh,on,nt,low⟩

/-- All output normals of height at least the heavy-coordinate width
are counted at once. The boundary term is linear in that width. -/
theorem nineBinary_aboveNormalWidth (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),
    ∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)) (Q : Fin 3 → Poly K 2),
    G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) →
    (∀ i,rename (fun j : Fin 2 ↦ σ (j.castAdd 7)) (Q i)=pderiv (σ (Fin.natAdd 6 i)) G) →
    (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q → ∀ (U W M : ℝ) (V : Set (Vec K 4)),
    1≤U → 1≤W → 0≤M → CardBound V M → CardBound {z : Vec K 2 × Vec K 4 × Vec K 3 |
      z.1∈integralBox K 2 U ∧ z.2.1∈V ∧ z.2.2∈integralBox K 3 W ∧
      eval (nineBinaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ z.1≠0 ∧ W≤Height.mulHeight (fun i ↦ eval z.1 (Q i))}
      (C*U^2*M*W) := by
  classical
  obtain ⟨c,pc,planes⟩ := heavyFibre (K:=K)
  let a := (3:ℝ)^finrank ℚ K
  have pa : 0<a := by dsimp only [a]; positivity
  refine ⟨2*a^2*c,by positivity,?_⟩
  intro G w σ Q hom weights high output quad ind U W M V hu hw pm width
  have wp := zero_lt_one.trans_le hw
  let H (t : Vec K 2) (i : Fin 3) := eval t (Q i)
  let Z (t : Vec K 2) (v : Vec K 4) := {h : Vec K 3 | h∈integralBox K 3 W ∧
    eval (nineBinaryCoordinates σ t v h) G=0 ∧ t≠0 ∧ W≤Height.mulHeight (H t)}
  have source : CardBound (integralBox K 2 U) (a^2*U^2) := by
    simpa [a] using supportedIntegralBox_count K (Finset.univ : Finset (Fin 2)) hu
  have cost (t : Vec K 2) (v : Vec K 4) : CardBound (Z t v) (2*c*W) := by
    by_cases ex : (Z t v).Nonempty
    · obtain ⟨h,hh⟩ := ex
      have nz : H t≠0 := fun eq ↦ hh.2.2.1 (((binaryQuadricBasis_projective Q quad ind).2.1 t).mp eq)
      have bound := planes W W hw hw (H t) (Z t v) nz hh.2.2.2 (fun _ hx ↦ hx.1) (fun x hx y hy ↦ by
        have eq := nineBinaryCoordinates_difference hom weights σ high Q output t v x y
        rw [hx.2.1,hy.2.1,sub_zero] at eq
        exact eq.symm)
      exact bound.weaken (le_of_eq (by field_simp; ring))
    rw [Set.not_nonempty_iff_eq_empty.mp ex]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  have count := nested (fun t ↦ {z : Vec K 4 × Vec K 3 | z.1∈V ∧ z.2∈Z t z.1}) source
    (by positivity : 0≤M*(2*c*W)) (fun t _ ↦ nested _ width (by positivity) (fun v _ ↦ cost t v))
  exact count.weaken (le_of_eq (by ring))

private theorem binaryMin {T J : ℝ} (t : 1≤T) (j : 1≤J) :
    min (T^2) (J^(1+1/100:ℝ)) ≤ T^(1/50:ℝ)*J := by
  have tp := zero_lt_one.trans_le t
  have jp := zero_lt_one.trans_le j
  by_cases low : J≤T^2
  · apply (min_le_right ..).trans
    rw [Real.rpow_add jp,Real.rpow_one,mul_comm J]
    apply mul_le_mul_of_nonneg_right _ jp.le
    calc J^(1/100:ℝ) ≤ (T^2)^(1/100:ℝ) := Real.rpow_le_rpow jp.le low (by norm_num)
         _ = _ := by rw [← Real.rpow_natCast_mul tp.le]; norm_num
  · exact (min_le_left ..).trans ((le_of_not_ge low).trans (le_mul_of_one_le_left jp.le (Real.one_le_rpow t (by norm_num))))

/-- Above the small-slope threshold one binary height layer costs at most
twice the coefficient factor times B^(159/16). The spare 1/16 pays the
two height sums. -/
theorem nineBinary_directionLayer_powers {B D U W T J M A : ℝ} (big : 1≤B) (unit : 1≤D)
    (ht : 1≤T) (tu : T≤U) (hj : 1≤J) (hw : 1≤W) (pm : 0≤M) (a : 0≤A)
    (light : U≤D*B^(51/50:ℝ)) (high : W≤D*B^(44/25:ℝ)) (mid : M≤A*D^4*B^(138/25:ℝ))
    (large : B^(1/8:ℝ)≤T) :
    min (T^2) (J^(1+1/100:ℝ))*(U/T)*M*(W+W^2/J) ≤ 2*A*D^7*B^(159/16:ℝ) := by
  have b := zero_lt_one.trans_le big
  have d := zero_lt_one.trans_le unit
  have t := zero_lt_one.trans_le ht
  have j := zero_lt_one.trans_le hj
  have u := t.trans_le tu
  have w := zero_lt_one.trans_le hw
  let N := min (T^2) (J^(1+1/100:ℝ))
  have low : N*(U/T)≤U^2 := calc
    _ ≤ T^2*(U/T) := mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
    _ = U*T := by field_simp
    _ ≤ U*U := by gcongr
    _ = _ := by ring
  have cut : B^(49/400:ℝ)≤T^(49/50:ℝ) := calc
    _ = (B^(1/8:ℝ))^(49/50:ℝ) := by rw [← Real.rpow_mul b.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg b.le _) large (by norm_num)
  have paid : N*(U/T)/J≤U/B^(49/400:ℝ) := calc
    _ ≤ (T^(1/50:ℝ)*J)*(U/T)/J := by gcongr; exact binaryMin ht hj
    _ = U/T^(49/50:ℝ) := by
      have sum : T^(1/50:ℝ)*T^(49/50:ℝ)=T := by rw [← Real.rpow_add t]; norm_num
      calc
        _ = U*T^(1/50:ℝ)/T := by field_simp
        _ = U*T^(1/50:ℝ)/(T^(1/50:ℝ)*T^(49/50:ℝ)) := congrArg (fun v : ℝ ↦ U*T^(1/50:ℝ)/v) sum.symm
        _ = _ := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left u.le (Real.rpow_pos_of_pos b _) cut
  have bd₁ : U^2*M*W≤A*D^7*B^(159/16:ℝ) := calc
    _ ≤ (D*B^(51/50:ℝ))^2*(A*D^4*B^(138/25:ℝ))*(D*B^(44/25:ℝ)) := by gcongr
    _ = A*D^7*B^(233/25:ℝ) := by
      rw [mul_pow,← Real.rpow_mul_natCast b.le,show (233/25:ℝ)=(51/50)*(2:ℕ)+(138/25+44/25) by norm_num,
        Real.rpow_add b _ (138/25+44/25:ℝ),Real.rpow_add b (138/25:ℝ) (44/25:ℝ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by norm_num)) (by positivity)
  have bd₂ : (U/B^(49/400:ℝ))*M*W^2≤A*D^7*B^(159/16:ℝ) := calc
    _ ≤ ((D*B^(51/50:ℝ))/B^(49/400:ℝ))*(A*D^4*B^(138/25:ℝ))*(D*B^(44/25:ℝ))^2 := by gcongr
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast b.le]
      have eq : B^(159/16:ℝ)*B^(49/400:ℝ)=B^(51/50:ℝ)*(B^(138/25:ℝ)*B^((44/25:ℝ)*(2:ℕ))) := by
        rw [← Real.rpow_add b,← Real.rpow_add b,← Real.rpow_add b]; norm_num
      calc
        _ = A*D^7*((B^(51/50:ℝ)*(B^(138/25:ℝ)*B^((44/25:ℝ)*(2:ℕ))))/B^(49/400:ℝ)) := by ring
        _ = _ := by rw [← eq,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos b _).ne']
  change N*(U/T)*M*(W+W^2/J) ≤ _
  calc
    _ = (N*(U/T))*M*W+(N*(U/T)/J)*M*W^2 := by ring
    _ ≤ U^2*M*W+(U/B^(49/400:ℝ))*M*W^2 := by gcongr
    _ ≤ _ := by linarith only [bd₁,bd₂]

end DimensionGrowth
