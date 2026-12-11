/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveDifferences
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveTranslations
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDyadicSums
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies

/-! The codimension-two curve estimate needed by the polar pencil estimates in singular
codimension four follows from the stated `Claim.topDegreeTwists` interface via the squared sum on
pairs, once the finite translation fibres of the good ternary curve slice have been certified. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem fourPolar_mapPairs {k E : Type} [Field k] [Field E] (ι : k →+* E) {m : ℕ}
    (S T : Set (Vec E m)) (x : Vec k (m+m)) :
    extendVec ι x∈fourPolarCurvePairs S T ↔
      x∈fourPolarCurvePairs {y | extendVec ι y∈S} {y | extendVec ι y∈T} := by
  change (extendVec ι (front x)∈S ∧ extendVec ι (back x)∈S ∧ front (extendVec ι x)-back (extendVec ι x)∉T) ↔ _
  rw [show front (extendVec ι x)-back (extendVec ι x)=extendVec ι (front x-back x) from funext fun i ↦ (ι.map_sub _ _).symm]
  rfl

private theorem fourPolar_pairOutput_fibres {k : Type} [Field k] {m : ℕ} (S T : Set (Vec k m))
    (finite : ∀ t∉T,(S ∩ {x | x-t∈S}).Finite) (t : Vec k m) :
    (fourPolarCurvePairs S T ∩ {x | front x-back x=t}).Finite := by
  by_cases ht : t∈T
  · apply Set.finite_empty.subset
    intro z hz
    exact (hz.1.2.2 (hz.2.symm ▸ ht)).elim
  apply (finite t ht).of_injOn (f:=front)
  · intro x hx
    refine ⟨hx.1.1,?_⟩
    have d : front x-back x=t := hx.2
    change front x-t∈S
    rw [←d,sub_sub_cancel]
    exact hx.1.2.1
  · intro x hx y hy head
    have dif : front x-back x=front y-back y := hx.2.trans hy.2.symm
    rw [head] at dif
    have tail : back x=back y := by
      simpa only [sub_sub_cancel] using congrArg (fun v ↦ front y-v) dif
    funext i
    cases i using Fin.addCases with
    | left j => exact congrFun head j
    | right j => exact congrFun tail j

/-- On the whole frequency space the usual amplitude is Q^(1/2); the first
jump costs Q^(3/4) in codimension one, and Q is needed only in codimension two.
The geometric masks and translation budget are the remaining slice inputs. -/
theorem fourPolar_curveDifferenceProfile (top : Claim.topDegreeTwists) (b d t : ℕ) :
    ∃ (a p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
    ∀ (S T : Set (Vec (Alg k) 3)), complexity S b → complexity (fourPolarCurvePairs S T) d →
    (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈S ↔ x∈S) →
    (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈T ↔ x∈T) →
    affineDim S=1 →
    (∀ z∉T,(S ∩ {x | x-z∈S}).Finite) → {z : Vec k 3 | geomGrid T z}.ncard≤t →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ∃ E₁ E₂ : Set (Vec (Alg k) 3),
      complexity E₁ a ∧ codimAtLeast E₁ 1 ∧ complexity E₂ a ∧ codimAtLeast E₂ 2 ∧
      ∀ v : Vec k 3, let A := phaseSum ψ {x | geomGrid S x} (dot v)
        let q := residueSize k
        ‖A‖≤C*q ∧ (¬geomGrid E₁ v → ‖A‖≤C*q^(1/2:ℝ)) ∧
          (¬geomGrid E₂ v → ‖A‖≤C*q^(3/4:ℝ)) := by
  obtain ⟨a,p,c,cp,curve⟩ := fourPolar_outputTrace top 3 3 b 1
  obtain ⟨a',p',f₀,fp,pairs⟩ := fourPolar_outputTrace top 6 3 d 1
  obtain ⟨u,gridBound⟩ := finiteFieldConstructible_count d 6
  let e := max f₀ u
  have ep : 0<e := fp.trans_le (le_max_left ..)
  let C := c+e+t*c+2
  have prod : 0≤(t:ℝ)*c := mul_nonneg (Nat.cast_nonneg _) cp.le
  have co : 1≤C := by dsimp [C];linarith
  have cle : c≤C := by dsimp [C];linarith
  have cap : e+t*c≤C^2 := (show e+t*c≤C by dsimp [C];linarith).trans
    (by simpa [sq] using le_mul_of_one_le_right (zero_le_one.trans co) co)
  refine ⟨max a (max 3 a'),max p p',C,zero_lt_one.trans_le co,?_⟩
  intro k _ _ high S T cs ct stableS stableT dim finite few ψ nontriv
  let V := {x : Vec k 3 | geomGrid S x}
  let Z := {x : Vec k 3 | geomGrid T x}
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  let X₁ : Fin 3 → Poly k 3 := X
  have fst (z : Vec (Alg k) 3) : (fun i ↦ eval z (geometric (X₁ i)))=z := by simp [X₁,geometric]
  obtain ⟨E₁,c₁,j₁,one⟩ := curve k ((le_max_left ..).trans_lt high) S X₁ cs (fun _ ↦ by simp [X₁]) stableS
    (fun y ↦ (Set.finite_singleton y).subset fun x hx ↦ (fst x).symm.trans hx.2) 1 le_rfl dim ψ nontriv
  let D (i : Fin 3) : Poly k 6 := X (i.castAdd 3)-X (i.natAdd 3)
  have delta (x : Vec (Alg k) 6) : (fun i ↦ eval x (geometric (D i)))=front (m:=3) (n:=3) x-back (m:=3) (n:=3) x := by
    funext i
    simp [D,geometric,front,back,-Fin.natAdd_eq_addNat]
  have stable (σ : Alg k ≃ₐ[k] Alg k) (x) : extendVec σ.toRingHom x∈fourPolarCurvePairs S T ↔ x∈fourPolarCurvePairs S T := by
    rw [fourPolar_mapPairs]
    change (_∈S ∧ _∈S ∧ _∉T) ↔ (front (m:=3) (n:=3) x∈S ∧ back (m:=3) (n:=3) x∈S ∧ front (m:=3) (n:=3) x-back (m:=3) (n:=3) x∉T)
    exact and_congr (stableS σ _) (and_congr (stableS σ _) (not_congr (stableT σ _)))
  let f (v : Vec k 3) (x : Vec k 6) := dot v (front (m:=3) (n:=3) x-back (m:=3) (n:=3) x)
  have eqS : {x : Vec k 6 | geomGrid (fourPolarCurvePairs S T) x}=fourPolarCurvePairs V Z := by
    ext x;exact fourPolar_mapPairs _ S T x
  have simple (v : Vec k 3) : ‖phaseSum ψ V (dot v)‖≤c*R ∧
      (¬geomGrid E₁ v → ‖phaseSum ψ V (dot v)‖≤c*R^(1/2:ℝ)) := by
    simpa only [X₁,eval_X,pow_one,Nat.cast_one,show (1:ℝ)-1/2=1/2 by norm_num,V,R] using one v
  obtain ⟨E₂,c₂,j₂,pairCap⟩ : ∃ E₂ : Set (Vec (Alg k) 3), complexity E₂ (max 3 a') ∧ codimAtLeast E₂ 2 ∧
      ∀ v : Vec k 3, ¬geomGrid E₂ v → ‖phaseSum ψ (fourPolarCurvePairs V Z) (f v)‖≤e*R^(3/2:ℝ) := by
    by_cases equality : affineDim (fourPolarCurvePairs S T)=2
    · obtain ⟨E₂,c₂,j₂,two⟩ := pairs k ((le_max_right ..).trans_lt high) (fourPolarCurvePairs S T) D ct
        (fun i ↦ (totalDegree_sub ..).trans (max_le (by simp) (by simp))) stable
        (fun y ↦ by simp only [delta];exact fourPolar_pairOutput_fibres S T finite y) 2 (by decide) equality ψ nontriv
      refine ⟨E₂,c₂.enlarge (le_max_right ..),j₂,fun v outside ↦ ?_⟩
      have h := (two v).2 outside
      have diff (x : Vec k 6) : (fun i ↦ eval x (D i))=front (m:=3) (n:=3) x-back (m:=3) (n:=3) x := by simp [D,-Fin.natAdd_eq_addNat];rfl
      apply (le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg rp.le _)))
      simpa only [diff,eqS,Nat.cast_ofNat,show (2:ℝ)-1/2=3/2 by norm_num] using h
    · have oneD := dimAtMost_of_affineDim_le (d:=1) S dim.le
      have upper := incidence_dimension_over_tail (fourPolarCurvePairs S T) ⟨_,ct⟩ S oneD
        (fun z hz ↦ hz.2.1) (e:=1) (fun y ↦ dimAtMost_subset (fun z hz ↦
          (show front (Fin.append z y)=z from funext fun j ↦ Fin.append_left ..) ▸ hz.1) oneD)
      have low : dimAtMost (fourPolarCurvePairs S T) (1:ℕ) := by
        rcases upper with empty|⟨i,di,cap⟩
        · exact Or.inl empty
        · have ne : i≠2 := fun h ↦ equality (by simpa only [h,Nat.cast_ofNat] using di)
          exact Or.inr ⟨i,di,by omega⟩
      have count := (gridBound k (fourPolarCurvePairs S T) 1 ct low).2
      rw [eqS,pow_one] at count
      refine ⟨∅,⟨le_max_left ..,[],by simp,by simp,by ext;simp⟩,Or.inl rfl,fun v _ ↦ ?_⟩
      apply (endpointPhaseSum_le_card ψ _ _).trans (count.trans ?_)
      have scale : R≤R^(3/2:ℝ) := (Real.rpow_one R).ge.trans (Real.rpow_le_rpow_of_exponent_le ro (by norm_num))
      exact mul_le_mul (le_max_right ..) scale rp.le ep.le
  have point : (V.ncard:ℝ)≤c*R := by
    have h := (simple 0).1
    rwa [phaseSum_zeroFrequency,Complex.norm_natCast] at h
  have moderate (v : Vec k 3) (outside : ¬geomGrid E₂ v) : ‖phaseSum ψ V (dot v)‖≤C*R^(3/4:ℝ) := by
    have omitted := fourPolar_curveSquare_omitTranslations V Z ψ v
    have nT : (Z.ncard:ℝ)≤t := by exact_mod_cast few
    have exc : (Z.ncard:ℝ)*V.ncard≤((t:ℝ)*c)*R^(3/2:ℝ) := calc
      _ ≤ (t:ℝ)*(c*R) := mul_le_mul nT point (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((t:ℝ)*c)*R^((1:ℝ)) := by rw [Real.rpow_one];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro (by norm_num)) prod
    have square := omitted.trans (add_le_add (pairCap v outside) exc)
    rw [←add_mul] at square
    have finish := square.trans (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg rp.le _))
    have id : (C*R^(3/4:ℝ))^2=C^2*R^(3/2:ℝ) := by
      rw [mul_pow,←Real.rpow_natCast (R^(3/4:ℝ)),←Real.rpow_mul rp.le];norm_num
    rw [←id] at finish
    exact le_of_sq_le_sq finish (mul_nonneg (zero_le_one.trans co) (Real.rpow_nonneg rp.le _))
  refine ⟨E₁,E₂,c₁.enlarge (le_max_left ..),j₁,c₂.enlarge (le_max_right ..),j₂,?_⟩
  intro v
  exact ⟨(simple v).1.trans (mul_le_mul_of_nonneg_right cle rp.le),fun out ↦
    ((simple v).2 out).trans (mul_le_mul_of_nonneg_right cle (Real.rpow_nonneg rp.le _)),moderate v⟩

end DimensionGrowth
