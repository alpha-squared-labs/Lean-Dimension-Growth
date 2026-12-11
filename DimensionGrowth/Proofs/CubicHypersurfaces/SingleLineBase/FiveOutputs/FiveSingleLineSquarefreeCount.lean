/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroCount

/-! The squarefree restriction to the two-normal base plane controls the
four-normal kernel. Its discriminant gives the exponent 22/3 for the
height cubed times the original vertex height. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

@[expose] def squarefreeRestrictionModel {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ G : Poly k 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧
    Squarefree (geometric (binaryRestriction G)) ∧
    presents F (fun p : Vec k 5 × Vec k 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)

theorem squarefreeRestriction_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      Squarefree (geometric (binaryRestriction G)) →
      planeHeight N.ker^3*planeHeight (kernelSpace F)≤C*coeffHeight F^(22/3:ℝ) := by
  obtain ⟨a,ha,discriminant⟩ := binarySquarefree_height K n
  obtain ⟨b,hb,frame⟩ := frameHeightBudget K n
  refine ⟨a^2*b,one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hb,?_⟩
  intro F G L N hom cubic smooth sur form sf
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
  let f := coeffHeight F
  let s := planeHeight N.ker
  let t := planeHeight Q.ker
  let v := planeHeight (kernelSpace F)
  have test (x) : x∈Q.ker ↔ (L x).2 1=0 ∧ (L x).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show Q x=0 from h) 0,congrFun (show Q x=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  have height : s≤a*f^(2/3:ℝ)*t := discriminant F G L N.ker Q.ker hom cubic sur form (fun _ ↦ Iff.rfl) test sf
  obtain ⟨_,budget⟩ := frame F G L hom cubic smooth sur form
  have fp : 0<f := mulHeight_pos _
  have sp : 0<s := mulHeight_pos _
  have vp : 0<v := mulHeight_pos _
  have short : t^2*s*v≤b*f^6 := by
    apply le_trans _ budget
    calc _ ≤ planeHeight u.ker*(t^2*s*v) :=
           le_mul_of_one_le_left (mul_nonneg (mul_nonneg (sq_nonneg t) sp.le) vp.le) (one_le_mulHeight _)
         _ = _ := by ring
  have power : (f^(2/3:ℝ))^2*f^6=f^(22/3:ℝ) := by
    rw [←Real.rpow_mul_natCast fp.le,←Real.rpow_natCast f 6,←Real.rpow_add fp]
    norm_num
  calc
    s^3*v = s^2*(s*v) := by ring
    _ ≤ (a*f^(2/3:ℝ)*t)^2*(s*v) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sp.le height _) (mul_pos sp vp).le
    _ = (a^2*(f^(2/3:ℝ))^2)*(t^2*s*v) := by ring
    _ ≤ (a^2*(f^(2/3:ℝ))^2)*(b*f^6) := mul_le_mul_of_nonneg_left short (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = a^2*b*((f^(2/3:ℝ))^2*f^6) := by ring
    _ = _ := by rw [power]

theorem squarefreeRestriction_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ squarefreeRestrictionModel F ∧ shortFree F (M*B)) := by
  apply restriction_shortFree_of_kernelHeight K n hn (fun G ↦ Squarefree (geometric (binaryRestriction G)))
  obtain ⟨c,hc,estimate⟩ := squarefreeRestriction_kernelHeight K n
  refine ⟨c,hc,?_⟩
  intro F G L N hom cubic smooth sur form sf
  apply (estimate F G L hom cubic smooth sur form sf).trans
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)
  rw [←Real.rpow_natCast (coeffHeight F) 9]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_mulHeight _) (by norm_num)

end DimensionGrowth.FiveSingleLine
