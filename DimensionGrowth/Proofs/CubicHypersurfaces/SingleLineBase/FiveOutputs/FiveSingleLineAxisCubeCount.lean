/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryRestriction
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff

/-! A triple root on the common radical axis controls the height of the
three-normal space itself. The four-normal height then lies below the
original-box counting threshold at every height below the strong cutoff. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

private theorem axisCube_budget {a b c f s r t u v : ℝ} (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (hf : 1≤f) (hs : 0<s) (hr : 0<r) (ht : 0<t) (hu : 1≤u) (hv : 0<v)
    (cube : r^3≤a*f*t^3) (square : u*s^2≤b*f*r^2) (frame : u*t^2*s*v≤c*f^6) :
    s^3*v≤(a*b*c)^3*f^9 := by
  have zeroA := zero_le_one.trans ha
  have zeroB := zero_le_one.trans hb
  have zeroC := zero_le_one.trans hc
  have zeroF := zero_le_one.trans hf
  have sq : s^2≤b*f*r^2 := (le_mul_of_one_le_left (sq_nonneg s) hu).trans square
  have det : t^2*s*v≤c*f^6 := (le_mul_of_one_le_left (by positivity : 0≤t^2*s*v) hu).trans
    ((by ring : u*(t^2*s*v)=u*t^2*s*v).le.trans frame)
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos ht 6)).mp
  calc
    _ = (s^2)^3*(t^2*s*v)^3 := by ring
    _ ≤ (b*f*r^2)^3*(c*f^6)^3 := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) sq 3)
      (pow_le_pow_left₀ (by positivity) det 3) (by positivity) (by positivity)
    _ = (b^3*c^3*f^21)*(r^3)^2 := by ring
    _ ≤ (b^3*c^3*f^21)*(a*f*t^3)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hr.le _) cube 2) (by positivity)
    _ = a^2*b^3*c^3*f^23*t^6 := by ring
    _ ≤ a^9*b^9*c^9*f^27*t^6 := by
      gcongr <;> decide
    _ = _ := by ring

/-- The third-coordinate cube on the original two-normal kernel recovers
the height of the three-normal kernel R. The coefficient may vary. -/
theorem axisCube_radicalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      let R := ((LinearMap.funLeft K K Fin.succ).comp N).ker
      let T := ((LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N).ker
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      (∃ a : K,a≠0 ∧ ∀ x∈T,eval x F=a*(N x 3)^3) →
      planeHeight R^3≤c*coeffHeight F*planeHeight T^3 := by
  obtain ⟨c,hc,cube⟩ := relativeCube_height K n 2
  refine ⟨c,hc,?_⟩
  rintro F G L N R T hom cubic onto form ⟨a,na,values⟩
  let z := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 3).comp N
  have flag := frameFlag hom cubic L onto form
  have dim := flag.axisDim
  change finrank K T+2=n at dim
  have cod : finrank K (coordinateAnnihilator T)=2 := by have := coordinateAnnihilator_rank T;omega
  have eq : T ⊓ z.ker=R := by
    ext x
    change ((fun i ↦ N x ((![1,2] : Fin 2 → Fin 4) i))=0 ∧ N x 3=0) ↔ Fin.tail (N x)=0
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact congrFun h.1 0 | exact congrFun h.1 1 | exact h.2,
      fun h ↦ ⟨funext fun i ↦ by fin_cases i <;> first | exact congrFun h 0 | exact congrFun h 1,congrFun h 2⟩⟩
  obtain ⟨p,hp⟩ := onto (0,![0,0,0,1])
  have pt : p∈T := by
    change (fun i ↦ (L p).2 ((![1,2] : Fin 2 → Fin 4) i))=0
    rw [hp];exact funext fun i ↦ by fin_cases i <;> rfl
  have nz : z p≠0 := by change (L p).2 3≠0;rw [hp];exact one_ne_zero
  exact eq ▸ cube F T a z hom cod na ⟨p,pt,nz⟩ values

/-- Nonzero binary cubes whose triple root is the common radical axis. -/
@[expose] def axisCubeRestriction {k : Type} [Field k] (G : Poly k 4) : Prop :=
  ∃ a : k,a≠0 ∧ ∀ y,eval y (binaryRestriction G)=a*(y 1)^3

theorem axisCubeRestriction_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      axisCubeRestriction G → planeHeight N.ker^3*planeHeight (kernelSpace F)≤C*coeffHeight F^9 := by
  obtain ⟨a,ha,cube⟩ := axisCube_radicalHeight K n
  obtain ⟨b,hb,square⟩ := freeSpace_axisSquareHeight K n
  obtain ⟨c,hc,frame⟩ := frameHeightBudget K n
  refine ⟨(a*b*c)^3,one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc),?_⟩
  rintro F G L N hom cubic smooth sur form ⟨v,nv,pure⟩
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  have test (x) : x∈Q.ker ↔ (L x).2 1=0 ∧ (L x).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show Q x=0 from h) 0,congrFun (show Q x=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  obtain ⟨_,_,val⟩ := restrictionData F G L sur form (S:=N.ker) (fun _ ↦ Iff.rfl) test
  have price := cube F G L hom cubic sur form ⟨v,nv,fun x hx ↦ (val x hx).trans (pure _)⟩
  obtain ⟨_,sq⟩ := square F G L hom cubic smooth sur form
  obtain ⟨_,budget⟩ := frame F G L hom cubic smooth sur form
  exact axisCube_budget ha hb hc (one_le_mulHeight _) (mulHeight_pos _) (mulHeight_pos _) (mulHeight_pos _)
    (one_le_mulHeight _) (mulHeight_pos _) price sq budget

theorem axisCubeRestriction_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ (∃ G : Poly K 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧
      axisCubeRestriction G ∧ presents F (fun p : Vec K 5 × Vec K 4 ↦
        dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)) ∧ shortFree F (M*B)) :=
  restriction_shortFree_of_kernelHeight K n hn axisCubeRestriction (axisCubeRestriction_kernelHeight K n)

end DimensionGrowth.FiveSingleLine
