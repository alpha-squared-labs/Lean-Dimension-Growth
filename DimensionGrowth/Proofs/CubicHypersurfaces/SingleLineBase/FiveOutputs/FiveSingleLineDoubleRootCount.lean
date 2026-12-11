/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularHyperplaneRelativeHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff

/-! On the strict double-root branch the root plane contains the
singular free space as a hyperplane. A nonzero coordinate polar on the
root plane bounds the height of that hyperplane. -/
public noncomputable section
open Module MvPolynomial Matrix Height
namespace DimensionGrowth.FiveSingleLine

/-- A nonzero cube over the ground field on the two-normal kernel. -/
@[expose] def binaryCubeRestriction {K : Type} [Field K] (G : Poly K 4) : Prop :=
  ∃ (a : K) (z : Vec K 2 →ₗ[K] K),a≠0 ∧ z≠0 ∧ ∀ y,eval y (binaryRestriction G)=a*(z y)^3

private theorem cube_of_frame {K : Type} [Field K] {n : ℕ} {F : Poly K n} {G : Poly K 4}
    {L : Vec K n →ₗ[K] Vec K 5 × Vec K 4} (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G)
    {S T : Submodule K (Vec K n)} (free : ∀ v,v∈S ↔ (L v).2=0)
    (base : ∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) (nonzero : binaryRestriction G≠0)
    [CharZero K] {a : K} (na : a≠0) {z : Vec K n →ₗ[K] K} (values : ∀ x∈T,eval x F=a*(z x)^3) :
    binaryCubeRestriction G := by
  obtain ⟨onto,_,evalT⟩ := restrictionData F G L sur form free base
  obtain ⟨J,right⟩ := ((readBinary L).comp T.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let g := z.comp (T.subtype.comp J)
  have cube (y) : eval y (binaryRestriction G)=a*(g y)^3 := by
    have hy : readBinary L (J y).val=y := DFunLike.congr_fun right y
    exact (hy ▸ evalT (J y).val (J y).property).symm.trans (values _ (J y).property)
  refine ⟨a,g,na,fun e ↦ nonzero (MvPolynomial.funext fun y ↦ ?_),cube⟩
  simp [cube,e]

private theorem doubleRoot_heightBudget {a b c f s d t u v : ℝ}
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hf : 0<f) (hs : 0<s) (hd : 0<d) (ht : 0<t)
    (hu : 1≤u) (hv : 1≤v)
    (polar : s≤a*f*d^2) (roots : s*d≤b*f*t^2) (frame : u*t^2*s*v≤c*f^6) :
    s^3*v≤(a*b*c)^2*f^9 := by
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  have cp := zero_lt_one.trans_le hc
  have up := zero_lt_one.trans_le hu
  have vp := zero_lt_one.trans_le hv
  have p := Real.log_le_log hs polar
  have q := Real.log_le_log (mul_pos hs hd) roots
  have l := Real.log_le_log (mul_pos (mul_pos (mul_pos up (sq_pos_of_pos ht)) hs) vp) frame
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at p q l ⊢
  linarith [Real.log_nonneg ha,Real.log_nonneg hb,Real.log_nonneg hc,Real.log_nonneg hu,Real.log_nonneg hv]

theorem doubleRoot_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → singularCodim F 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      binaryRestriction G≠0 → ¬Squarefree (geometric (binaryRestriction G)) → ¬binaryCubeRestriction G →
      planeHeight N.ker^3*planeHeight (kernelSpace F)≤C*coeffHeight F^9 := by
  obtain ⟨a,ha,component⟩ := singularHyperplane_relativeHeight K n 3
  obtain ⟨b,hb,roots⟩ := binaryRepeated_height K n
  obtain ⟨c,hc,minors⟩ := frameHeightBudget K n
  refine ⟨(a*b*c)^2,one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc),?_⟩
  intro F G L N hom cod cubic smooth sur form nonzero repeated noncube
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  have base (x) : x∈Q.ker ↔ (L x).2 1=0 ∧ (L x).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show Q x=0 from h) 0,congrFun (show Q x=0 from h) 1⟩,
     fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  have flag := frameFlag hom cubic L sur form
  obtain ⟨z,_,D,inc,_,dd,_,mixed | ⟨d,nd,values,_⟩⟩ := roots F G L N.ker Q.ker hom cubic sur form (fun _ ↦ Iff.rfl) base nonzero repeated
  · have dimS : finrank K N.ker+4=n := flag.kernelDim
    have dimT : finrank K Q.ker+2=n := flag.axisDim
    have h1 := component F N.ker D hom cod (by omega) inc (by omega) flag.singular
    let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
    exact doubleRoot_heightBudget ha hb hc (mulHeight_pos _) (mulHeight_pos _) (mulHeight_pos _) (mulHeight_pos _)
      (show 1≤planeHeight u.ker from one_le_mulHeight _) (one_le_mulHeight _) h1 mixed.2.2
      (minors F G L hom cubic smooth sur form).2
  · exact (noncube (cube_of_frame sur form (S:=N.ker) (fun _ ↦ Iff.rfl) base nonzero nd values)).elim

theorem doubleRoot_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧
      (∃ G : Poly K 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧ binaryRestriction G≠0 ∧
        ¬Squarefree (geometric (binaryRestriction G)) ∧ ¬binaryCubeRestriction G ∧ presents F
          (fun p : Vec K 5 × Vec K 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)) ∧ shortFree F (M*B)) := by
  obtain ⟨a,ha,height⟩ := doubleRoot_kernelHeight K n
  obtain ⟨b,hb,vertex⟩ := shortFree_vertexHeight K n
  obtain ⟨M,one,count⟩ := fiveSingleLine_smallKernel_shortFree K n hn (a*b) (one_le_mul_of_one_le_of_one_le ha hb)
  refine ⟨M,one,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,bound⟩ := ((strongCoefficientCutoff_proved K n).union count) ε ep
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨cod,⟨G,cubic,smooth,nz,rep,nc,L,sur,form⟩,short⟩
  apply bound F geo B two
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  have eff := fiveSingleLineRadicalModel_effective (F:=F) ⟨G,cubic,smooth,L,sur,form⟩
  have big : 1≤B := by linarith
  have long := vertex F M B one (zero_le_one.trans big) short
  rw [eff] at long
  exact Or.inr ⟨eff,⟨_,_,_,frameFlag geo.1 cubic L sur form,zeroRestriction_height_at_cutoff hn ha hb big
    (mulHeight_pos _).le (mulHeight_pos _).le (height F G L geo.1 cod cubic smooth sur form nz rep nc) long (le_of_not_ge high)⟩,short⟩

end DimensionGrowth.FiveSingleLine
