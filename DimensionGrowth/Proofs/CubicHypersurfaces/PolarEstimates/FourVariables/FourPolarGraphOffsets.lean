/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOriginalWeight
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.GraphShiftCorrelation
import all DimensionGrowth.Proofs.ExponentialSums.Differencing.GraphShiftCorrelation
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOriginalWeight
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Sum the original codimension-four correlation over bounded graph offsets.
The cost of a slice can vary with its offset.  Only the active coordinates
are smoothed by the integral-basis weight in the input estimates. -/

public noncomputable section
open NumberField Module Matrix
open scoped SchwartzMap Classical
namespace DimensionGrowth

private theorem graphTwist {k : Type} [Field k] {m s : ℕ} (L : Vec k m →ₗ[k] Vec k s)
    (l : Vec k (m+s)) :
    ∃ v : Vec k m, ∀ x z, dot l (Fin.append x (z+L x))=dot (back l) z+dot v x := by
  let f := (dotProductEquiv k (Fin s) (back l)).comp L
  let u := (dotProductEquiv k (Fin m)).symm f
  have linear (x : Vec k m) : dot (back l) (L x)=dot u x := by
    change f x=(dotProductEquiv k (Fin m) u) x
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨front l+u,fun x z ↦ ?_⟩
  have split : dot l (Fin.append x (z+L x))=dot (front l) x+dot (back l) (z+L x) := by
    simp [dot,front,back,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
  change _=dot (back l) z + (front l+u) ⬝ᵥ x
  rw [split,add_dotProduct,show dot (back l) (z+L x)=dot (back l) z+dot (back l) (L x) from dotProduct_add ..,linear]
  change dot (front l) x+(dot (back l) z+dot u x) = dot (back l) z+(dot (front l) x+dot u x)
  abel

private theorem boxWeight_front_nonzero {K : Type} [Field K] [NumberField K] {m s : ℕ}
    (B : ℝ) (y : Vec (𝓞 K) (m+s)) (hy : boxWeight B y≠0) :
    boxWeight B (front (m:=m) (n:=s) y)≠0 := by
  have split : boxWeight B y=boxWeight B (front (m:=m) (n:=s) y)*boxWeight B (back (m:=m) (n:=s) y) := by
    simp [boxWeight,front,back,Fin.prod_univ_add,-Fin.natAdd_eq_addNat]
  exact left_ne_zero_of_mul (split ▸ hy)

/-- The local bound `cost z` may distinguish good and bad offsets.  The
outer sum is over a single explicitly bounded original lattice box. The
graph and its reduction are chosen after the prime and displacement. -/
theorem fourPolar_graphOffsetCorrelation (K : Type) [Field K] [NumberField K] (m s : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (P : ℝ), 1≤P ∧ (∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) ∧
      (∀ j t,0<t → ∀ x : Vec (𝓞 K) j,cutoffProduct b u t x≠0 →
        ∀ i,integralWidth (x i:K) (P*t^(finrank ℚ K))) ∧
      ∀ A ≥ max P (2^(finrank ℚ K):ℝ), ∃ C>0, ∃ B₀ : ℝ, ∀ B ≥ B₀,
        ∃ T : Finset (Vec (𝓞 K) s),
        (∀ z,z∈T ↔ ∀ i,integralWidth (z i:K) ((2^(finrank ℚ K)*A)*B)) ∧
        (T.card:ℝ)≤((3^(finrank ℚ K):ℝ)*(2^(finrank ℚ K)*A))^s*B^s ∧
        ∀ (t : ℝ) (tp : 0<t), t^(finrank ℚ K)=B →
        ∀ (J : Ideal (𝓞 K)) (big : J∈primeDyad K (B^(6/5:ℝ))),
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
          ∀ (F : Poly (𝓞 K) (m+s)) (h : Vec (𝓞 K) (m+s))
            (lift : Vec (𝓞 K) m → Vec (𝓞 K) s) (L : Vec (𝓞 K ⧸ J) m →ₗ[𝓞 K ⧸ J] Vec (𝓞 K ⧸ J) s),
          let red := Ideal.Quotient.mk J
          (∀ x,red ∘ lift x=L (red ∘ x)) →
          (∀ x,shiftProduct b w t tp (front h) x≠0 → ∀ i,integralWidth (lift x i:K) (A*B)) →
          ∀ cost : Vec (𝓞 K) s → ℝ, (∀ z∈T,0≤cost z) →
          (∀ z∈T, ∀ l, ‖∑' x : Vec (𝓞 K) m,
            let y := Fin.append x (z+lift x)
            shiftProduct b w t tp (front h) x*((integralCentered F J (y+h):ℂ)*(integralCentered F J y:ℂ))*
              ψ (dot l (red ∘ x))‖≤cost z) →
          |corr F J B h|≤C*∑ z∈T,cost z := by
  let R := (2:ℝ)^(finrank ℚ K)
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  obtain ⟨u,w,P,po,hw,cut⟩ := fourPolar_cutoffPlateau b
  refine ⟨u,w,P,po,hw,fun j t tp ↦ (cut j t tp).2.2,?_⟩
  intro A large
  have pa : P≤A := (le_max_left ..).trans large
  have ra : R≤A := (le_max_right ..).trans large
  have ao := po.trans pa
  let D := R*A
  let M := R*D
  have ad : A≤D := le_mul_of_one_le_left (zero_le_one.trans ao) ro
  have dm : D≤M := le_mul_of_one_le_left (zero_le_one.trans (ao.trans ad)) ro
  obtain ⟨C,cp,B₁,transfer⟩ := archimedeanBoxCorrelation_of_finiteTwists K (m+s) ((ao.trans ad).trans dm)
  refine ⟨C,cp,max 1 B₁,?_⟩
  intro B high
  have bo : 1≤B := (le_max_left ..).trans high
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,offsets,count⟩ := cutoffGrid (K:=K) s bo (ao.trans ad)
  refine ⟨T,offsets,count,?_⟩
  intro t tp vol J big
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nontriv F h lift L red mapped lifted cost nonneg localBounds
  let U := shiftProduct b w t tp (front (m:=m) (n:=s) h)
  let e := graphIndex lift
  let point (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) := e (z,x)
  let G (y : Vec (𝓞 K) (m+s)) := (integralCentered F J (y+h):ℂ)*(integralCentered F J y:ℂ)
  let integrand (y : Vec (𝓞 K) (m+s)) := boxWeight B (y+h)*boxWeight B y*integralCentered F J (y+h)*integralCentered F J y
  obtain ⟨finite,plateau,outer⟩ := cut m t tp
  rw [vol] at plateau outer
  have hcut (x : Vec (𝓞 K) m) : U x=(cutoffProduct b u t (x+front h):ℂ)*(cutoffProduct b u t x:ℂ) :=
    shiftProduct_endpoints b (fun z ↦ (hw z).1) t tp _ _
  have Xwidth (x) (hx : U x≠0) := outer x (fun zero ↦ hx (by simp [hcut,zero]))
  have finU : (Function.support U).Finite := finite.subset (fun x hx ↦
    fun zero ↦ hx (by simp [hcut,zero]))
  let H := finU.toFinset
  have present (x : Vec (𝓞 K) m) : x∈H ↔ U x≠0 := finU.mem_toFinset
  have widen {x : 𝓞 K} {a c : ℝ} (le : a≤c) (ok : integralWidth (x:K) (a*B)) :
      integralWidth (x:K) (c*B) := ⟨ok.1,fun v ↦ (ok.2 v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  have plateauU (y : Vec (𝓞 K) (m+s)) (end₁ : boxWeight B (y+h)≠0) (end₀ : boxWeight B y≠0) :
      U (front y)=1 := by
    rw [hcut,plateau (front y) (boxWeight_front_nonzero B y end₀),
      plateau (front y+front h) (boxWeight_front_nonzero B (y+h) end₁)]
    simp
  have cover (y : Vec (𝓞 K) (m+s)) (ny : integrand y≠0) : e.symm y∈T×ˢH := by
    have end₁ : boxWeight B (y+h)≠0 := fun zero ↦ ny (by simp [integrand,zero])
    have end₀ : boxWeight B y≠0 := fun zero ↦ ny (by simp [integrand,zero])
    have presentU := (plateauU y end₁ end₀).trans_ne one_ne_zero
    change (back y-lift (front y),front y)∈T×ˢH
    refine Finset.mem_product.mpr ⟨(offsets _).mpr ?_,(present _).mpr presentU⟩
    intro i
    have box := (shiftBoxWeight_bounds bp y).2.2 end₀
    have tz : integralWidth ((back (m:=m) y i:𝓞 K):K) (A*B) :=
      widen ra ⟨box.1 _,box.2 _⟩
    have v := lifted _ presentU i
    have neg : integralWidth (-(lift (front y) i:K)) (A*B) :=
      ⟨v.1.neg,fun p ↦ by change p.val (-_)^_≤_;rw [p.val.map_neg];exact v.2 p⟩
    simpa [D,R,mul_assoc,sub_eq_add_neg,Pi.add_apply] using
      integralWidth_add_same (mul_nonneg (zero_le_one.trans ao) bp.le) tz neg
  let kernel (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) := U x*G (point z x)
  have slice (z : Vec (𝓞 K) s) (hz : z∈T) :
      ‖∑ x∈H,(boxWeight B (point z x+h):ℂ)*(boxWeight B (point z x):ℂ)*kernel z x‖≤C*cost z := by
    apply transfer B ((le_max_right ..).trans high) J big ψ nontriv H (point z) (kernel z) h (nonneg z hz)
    · intro x hx i
      cases i using Fin.addCases with
      | left i =>
        simpa [point,e,graphIndex,-Fin.natAdd_eq_addNat] using
          (widen ((pa.trans ad).trans dm) (Xwidth x ((present x).mp hx) i))
      | right i =>
        have sum := integralWidth_add_same (mul_nonneg (zero_le_one.trans (ao.trans ad)) bp.le)
          ((offsets z).mp hz i) (widen ad (lifted _ ((present x).mp hx) i))
        simpa [point,e,graphIndex,M,R,mul_assoc,Pi.add_apply,-Fin.natAdd_eq_addNat] using sum
    intro l
    obtain ⟨v,linear⟩ := graphTwist L l
    have rep (x : Vec (𝓞 K) m) :
        red ∘ point z x=Fin.append (red ∘ x) ((red ∘ z)+L (red ∘ x)) := by
      rw [←mapped]
      funext i; cases i using Fin.addCases <;> simp [point,e,graphIndex,-Fin.natAdd_eq_addNat]
    have hslice := localBounds z hz v
    change ‖∑' x,kernel z x*ψ (dot v (red ∘ x))‖≤cost z at hslice
    rw [tsum_eq_sum (s:=H) (fun x hx ↦ by
      have ux := not_not.mp (mt (present x).mpr hx)
      simp [kernel,ux])] at hslice
    change ‖∑ x∈H,ψ (dot l (red ∘ point z x))*kernel z x‖≤cost z
    simp_rw [rep,linear,AddChar.map_add_eq_mul,mul_assoc,←Finset.mul_sum]
    simpa only [norm_mul,AddChar.norm_apply,one_mul,mul_one,mul_comm (ψ _) _] using hslice
  have original : corr F J B h=∑ z∈T,∑ x∈H,integrand (point z x) := by
    change (∑ᶠ y,integrand y)=_
    rw [finsum_eq_sum_of_support_subset integrand (s:=(T×ˢH).map e.toEmbedding) (fun y ny ↦
      Finset.mem_map.mpr ⟨_,cover y ny,e.apply_symm_apply y⟩),Finset.sum_map,Finset.sum_product]
    rfl
  have value (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) :
      (boxWeight B (point z x+h):ℂ)*(boxWeight B (point z x):ℂ)*kernel z x=(integrand (point z x):ℂ) := by
    by_cases end₁ : boxWeight B (point z x+h)=0
    · simp [integrand,end₁]
    by_cases end₀ : boxWeight B (point z x)=0
    · simp [integrand,end₀]
    have frontx : front (m:=m) (n:=s) (point z x)=x := funext fun i ↦ Fin.append_left ..
    have ux : U x=1 := frontx ▸ plateauU (point z x) end₁ end₀
    simp [kernel,G,integrand,ux,mul_assoc]
  rw [original]
  have each (z : Vec (𝓞 K) s) (hz : z∈T) : |∑ x∈H,integrand (point z x)|≤C*cost z := by
    simpa only [value,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using slice z hz
  simpa only [Finset.mul_sum] using
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum each)

end DimensionGrowth
