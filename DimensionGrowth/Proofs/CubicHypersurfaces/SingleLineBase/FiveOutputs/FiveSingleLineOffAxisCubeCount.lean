/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePurePencil
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.BilinearRankTwoCofactor
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSeparatedCube
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularHyperplaneRelativeHeight
import all DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicPolarCofactorHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryRestriction
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight

/-! Height budget at the endpoint 19/25 for a triple root distinct from
the common radical axis. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

private theorem pencil_height_of_tests (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c≥(1:ℝ),∀ (F : Poly K n) (H T : Submodule K (Vec K n)) (z : Vec K n →ₗ[K] K) (J : H →ₗ[K] (T →ₗ[K] K)),
      F.IsHomogeneous 3 → finrank K H+1=n → finrank K T+2=n → (∃ x∈T,z x≠0) →
      (∀ (h : H) (x : T),eval x.val (polar F h.val)=z x.val*J h x) → finrank K J.range=2 →
      planeHeight (T ⊓ z.ker)^2*planeHeight (J.ker.map H.subtype) ≤ c*coeffHeight F^2*planeHeight H*planeHeight T^3 := by
  obtain ⟨a,ha,below⟩ := pencilTests_radicalsHeight K n 1 2
  obtain ⟨b,hb,above⟩ := pencilTests_height K n 1 2
  refine ⟨a*b^2,one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb),?_⟩
  intro F H T z J hom dh dt active split rank
  obtain ⟨A,sa,rfl⟩ := kernelMatrix H dh
  obtain ⟨W,sw,rfl⟩ := kernelMatrix T dt
  let u := planeHeight A.mulVecLin.ker
  let t := planeHeight W.mulVecLin.ker
  let d := planeHeight (J.ker.map A.mulVecLin.ker.subtype)
  let r := planeHeight (W.mulVecLin.ker ⊓ z.ker)
  let m := mulHeight (pencilTests A W J)
  let f := coeffHeight F
  obtain ⟨nonzero,lower⟩ := below A W J sa sw rank
  have low : d*u*t≤a*m^2 := by
    apply le_trans _ lower
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mulHeight_pos _).le (one_le_mulHeight _)) (mulHeight_pos _).le) (mulHeight_pos _).le
  have high : r*m≤b*f*u*t^2 := above F A W z J hom sa sw active nonzero split
  have hp : 0<u := mulHeight_pos _
  have tp : 0<t := mulHeight_pos _
  apply (mul_le_mul_iff_left₀ (mul_pos hp tp)).mp
  change r^2*d*(u*t)≤a*b^2*f^2*u*t^3*(u*t)
  calc _ = r^2*(d*u*t) := by ring
       _ ≤ r^2*(a*m^2) := mul_le_mul_of_nonneg_left low (sq_nonneg _)
       _ = a*(r*m)^2 := by ring
       _ ≤ a*(b*f*u*t^2)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (mulHeight_pos _).le (mulHeight_pos _).le) high _) (zero_le_one.trans ha)
       _ = _ := by ring

private theorem offAxis_budget {a b c g f s r t d u v : ℝ} (ha : 0≤a) (hg : 0≤g)
    (hf : 0<f) (hs : 0<s) (ht : 0<t) (hd : 0<d) (hu : 1≤u) (hv : 0<v)
    (square : u*s^2≤a*f*r^2) (pencil : r^2*d≤b*f^2*u*t^3) (short : s≤g*f*d^2)
    (minor : u*t^2*s*v≤c*f^6) : s^8*v^3≤g*(a*b)^2*c^3*f^25 := by
  have sd : s^2*d≤a*b*f^3*t^3 := by
    apply (mul_le_mul_iff_of_pos_left (zero_lt_one.trans_le hu)).mp
    calc u*(s^2*d) = (u*s^2)*d := by ring
         _ ≤ (a*f*r^2)*d := mul_le_mul_of_nonneg_right square hd.le
         _ = (a*f)*(r^2*d) := by ring
         _ ≤ (a*f)*(b*f^2*u*t^3) := mul_le_mul_of_nonneg_left pencil (mul_nonneg ha hf.le)
         _ = _ := by ring
  have s5 : s^5≤g*(a*b)^2*f^7*t^6 := by
    calc _ = s*s^4 := by ring
         _ ≤ (g*f*d^2)*s^4 := mul_le_mul_of_nonneg_right short (pow_nonneg hs.le _)
         _ = (g*f)*(s^2*d)^2 := by ring
         _ ≤ (g*f)*(a*b*f^3*t^3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sd _) (mul_nonneg hg hf.le)
         _ = _ := by ring
  have thin : t^2*s*v≤c*f^6 := (le_mul_of_one_le_left (by positivity : 0≤t^2*s*v) hu).trans
    ((by ring : u*(t^2*s*v)=u*t^2*s*v).le.trans minor)
  apply (mul_le_mul_iff_left₀ (pow_pos ht 6)).mp
  calc _ = s^5*(t^2*s*v)^3 := by ring
       _ ≤ (g*(a*b)^2*f^7*t^6)*(c*f^6)^3 := mul_le_mul s5 (pow_le_pow_left₀ (by positivity) thin _) (by positivity) (by positivity)
       _ = _ := by ring

private theorem offAxis_at_cutoff {n : ℕ} (hn : 10≤n) {b c B f s v : ℝ} (hb : 1≤b) (hc : 1≤c)
    (big : 1≤B) (hf : 0≤f) (hs : 0≤s) (height : s^8*v^3≤c*f^25) (long : B^(n-9)≤b*v)
    (low : f≤B^(19/25:ℝ)) : s≤(c*b^3)*B^(((n:ℝ)-6)/2) := by
  have bp := zero_lt_one.trans_le big
  have unit := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb (n:=3))
  have exponent : (19/25:ℝ)*25≤((n:ℝ)-6)/2*8+(n-9:ℕ)*3 := by
    rw [Nat.cast_sub (by omega : 9≤n)]
    have dim : (10:ℝ)≤n := by exact_mod_cast hn
    linarith
  have power : f^25≤(B^(((n:ℝ)-6)/2))^8*(B^(n-9))^3 := by
    apply (pow_le_pow_left₀ hf low 25).trans
    rw [←Real.rpow_natCast B (n-9),←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le,
      ←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
    exact Real.rpow_le_rpow_of_exponent_le big exponent
  apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg bp.le _))
  apply (mul_le_mul_iff_left₀ (pow_pos (pow_pos bp (n-9)) 3)).mp
  calc s^8*(B^(n-9))^3 ≤ s^8*(b*v)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg bp.le _) long _) (pow_nonneg hs _)
       _ = b^3*(s^8*v^3) := by ring
       _ ≤ b^3*(c*f^25) := mul_le_mul_of_nonneg_left height (pow_nonneg (zero_le_one.trans hb) _)
       _ = (c*b^3)*f^25 := by ring
       _ ≤ (c*b^3)*((B^(((n:ℝ)-6)/2))^8*(B^(n-9))^3) := mul_le_mul_of_nonneg_left power (zero_le_one.trans unit)
       _ ≤ (c*b^3)^8*((B^(((n:ℝ)-6)/2))^8*(B^(n-9))^3) := mul_le_mul_of_nonneg_right (le_self_pow₀ unit (by decide)) (by positivity)
       _ = _ := by ring

/-- The critical coefficient exponent retains three copies of the original
vertex height, including the case of a single long vertex direction. -/
theorem offAxisCubeRestriction_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      singularCodim F 3 → offAxisCubeRestriction G →
      planeHeight N.ker^8*planeHeight (kernelSpace F)^3≤C*coeffHeight F^25 := by
  obtain ⟨a,ha,square⟩ := freeSpace_axisSquareHeight K n
  obtain ⟨b,hb,mixed⟩ := pencil_height_of_tests K n
  obtain ⟨c,hc,frame⟩ := frameHeightBudget K n
  obtain ⟨g,hg,factor⟩ := singularHyperplane_relativeHeight K n 3
  refine ⟨g*(a*b)^2*c^3,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le ha hb))) (one_le_pow₀ hc),?_⟩
  rintro F G L N hom cubic smooth sur form cod ⟨k,j,nk,pure⟩
  let S := N.ker
  let T := ((LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N).ker
  let P := (LinearMap.funLeft K K Fin.succ).comp N
  let z := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 3).comp N
  let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
  let H := u.ker
  let D := H ⊓ T
  let w := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 0).comp N + j • z
  have test (x) : x∈T ↔ (L x).2 1=0 ∧ (L x).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show (fun i ↦ (L x).2 ((![1,2] : Fin 2 → Fin 4) i))=0 from h) 0,
      congrFun (show (fun i ↦ (L x).2 ((![1,2] : Fin 2 → Fin 4) i))=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  obtain ⟨_,_,restrict⟩ := restrictionData F G L sur form (S:=S) (fun _ ↦ Iff.rfl) test
  have curve (x) (hx : x∈T) : eval x F=k*(w x)^3 := (restrict x hx).trans (pure _)
  have away : eval (Pi.single 0 1) G≠0 := by
    have y := pure (![1,0] : Vec K 2)
    have value : axes (![1,0] : Vec K 2)=Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [axes]
    simpa [binaryRestriction,eval_linearPullback,value] using y.trans_ne (by simpa using nk)
  obtain ⟨J,split,ker,rank⟩ := pureRestriction_rankTwo F G L hom cubic sur form away ⟨k,w,nk,curve⟩
  have flag := frameFlag hom cubic L sur form
  obtain ⟨nu,sq⟩ := square F G L hom cubic smooth sur form
  have dh : finrank K H+1=n := (Dual.finrank_ker_add_one_of_ne_zero nu).trans (finrank_fin_fun K)
  obtain ⟨p,hp⟩ := sur (0,![0,0,0,1])
  have pt : p∈T := (test _).mpr (by simp [hp])
  have zp : z p≠0 := by change (L p).2 3≠0;rw [hp];exact one_ne_zero
  have rad : T ⊓ z.ker=P.ker := by
    ext x
    rw [Submodule.mem_inf,test]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1.1 | exact h.1.2 | exact h.2,
      fun h ↦ ⟨⟨congrFun (show P x=0 from h) 0,congrFun (show P x=0 from h) 1⟩,congrFun (show P x=0 from h) 2⟩⟩
  have jk : J.ker.map H.subtype=D := by rw [ker,Submodule.map_comap_subtype]
  have price := mixed F H T z J hom dh flag.axisDim ⟨p,pt,zp⟩ split rank
  rw [rad,jk] at price
  have dj := J.finrank_range_add_finrank_ker
  rw [rank,←Submodule.finrank_map_subtype_eq,jk] at dj
  change 2+finrank K D=finrank K H at dj
  have ds : finrank K S+4=n := flag.kernelDim
  have inside : S≤D := fun x hx ↦ ⟨show u x=0 by change gradientAt G (Pi.single 0 1) ⬝ᵥ (N x)=0;rw [show N x=0 from hx,dotProduct_zero],
     flag.radical_le (flag.kernel_le hx)⟩
  have small := factor F S D hom cod (by omega) inside (by omega) flag.singular
  obtain ⟨_,budget⟩ := frame F G L hom cubic smooth sur form
  exact offAxis_budget (zero_le_one.trans ha) (zero_le_one.trans hg) (mulHeight_pos _) (mulHeight_pos _) (mulHeight_pos _)
    (mulHeight_pos _) (one_le_mulHeight _) (mulHeight_pos _) sq price small budget

/-- All short-free boxes of the off-axis cube have the uniform projective
count over K, with both endpoints of the coefficient split included. -/
theorem offAxisCubeRestriction_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ (∃ G : Poly K 4, G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧
      offAxisCubeRestriction G ∧ presents F (fun p : Vec K 5 × Vec K 4 ↦
        dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)) ∧ shortFree F (M*B)) := by
  obtain ⟨c,hc,price⟩ := offAxisCubeRestriction_kernelHeight K n
  obtain ⟨b,hb,vertex⟩ := shortFree_vertexHeight K n
  obtain ⟨M,one,count⟩ := fiveSingleLine_smallKernel_shortFree K n hn (c*b^3) (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb))
  refine ⟨M,one,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,bound⟩ := ((strongCoefficientCutoff_proved K n).union count) ε ep
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨cod,⟨G,cubic,smooth,shape,L,sur,form⟩,short⟩
  apply bound F geo B two
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  have eff := fiveSingleLineRadicalModel_effective (F:=F) ⟨G,cubic,smooth,L,sur,form⟩
  have big : 1≤B := by linarith
  have long := vertex F M B one (zero_le_one.trans big) short
  rw [eff] at long
  exact Or.inr ⟨eff,⟨_,_,_,frameFlag geo.1 cubic L sur form,offAxis_at_cutoff hn hb hc big
    (mulHeight_pos _).le (mulHeight_pos _).le (price F G L geo.1 cubic smooth sur form cod shape) long (le_of_not_ge high)⟩,short⟩

end DimensionGrowth.FiveSingleLine
