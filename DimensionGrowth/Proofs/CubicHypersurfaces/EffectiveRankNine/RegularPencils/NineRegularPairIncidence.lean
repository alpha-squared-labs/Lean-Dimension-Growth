/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularOrdinaryPair
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs

/-! The projection from the original displacement and frequency and the two
scalar variables uses the actual gradient-translated common-family parameter. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K]

def pairIncidence (F : Poly K (6+3)) (S : Set (Vec K (3+(6+3)))) (z : Vec K (9+9)) : Set (Vec K 2) :=
  {s | scalarScale s≠0 ∧ pairParameter F (front (n:=9) z) (back (m:=9) z) s∈S}

/-- The gradient is quadratic and the scalar scale is cubic, so all joint
frequency coordinates are polynomials of degree at most five. -/
theorem pairIncidence_complexity (b : ℕ) : ∃ c : ℕ,∀ (K : Type) [Field K] [IsAlgClosed K]
    (F : Poly K (6+3)), F.IsHomogeneous 3 → ∀ (S : Set (Vec K (3+(6+3)))), complexity S b →
      complexity (joint (pairIncidence F S)) c := by
  let n := (9+9)+2
  let b₁ := n+(3+1)+1
  let b₂ := n+b+b*5
  refine ⟨b₁+b₂+b₁*b₂,?_⟩
  intro K _ _ F hom S cx
  let h (i : Fin 9) : Fin n := (i.castAdd 9).castAdd 2
  let w (i : Fin 9) : Fin n := (i.natAdd 9).castAdd 2
  let s (i : Fin 2) : Fin n := i.natAdd (9+9)
  let U : Poly K n := X (s 0)*X (s 1)*(1-X (s 1))
  let q (j : Fin 9) : Poly K n := X (w j)+U*rename h (pderiv j F)
  let a : Fin 3 → Poly K n := ![X (s 0),X (s 1),X (h ((0:Fin 3).natAdd 6))]
  let J := Fin.append a (Fin.append (fun i : Fin 6 ↦ C ((2:K)⁻¹)*q (i.castAdd 3))
    (fun j : Fin 3 ↦ q (j.natAdd 6)))
  have degP : ((X (s 0)*X (s 1) : Poly K n)).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have degL : (1-X (s 1) : Poly K n).totalDegree≤1 := (totalDegree_sub ..).trans (by simp)
  have ud : U.totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add degP degL)
  have qd (i : Fin 9) : (q i).totalDegree≤5 := (totalDegree_add ..).trans (max_le (by simp)
    ((totalDegree_mul ..).trans (Nat.add_le_add ud ((totalDegree_rename_le ..).trans
      (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))))
  have jd (i) : (J i).totalDegree≤5 := by
    cases i using Fin.addCases with
    | left j =>
      rw [show J (j.castAdd 9)=a j from Fin.append_left ..]
      fin_cases j <;> simp [a]
    | right j =>
      rw [show J (j.natAdd 3)=_ from Fin.append_right ..]
      cases j using Fin.addCases with
      | left i => rw [Fin.append_left];exact (totalDegree_mul ..).trans (by simpa using qd (i.castAdd 3))
      | right i => rw [Fin.append_right];exact qd (i.natAdd 6)
  have mapEq (y : Vec K n) : topTwistChartMap J y=
      pairParameter F (front (n:=9) (front (n:=2) y)) (back (m:=9) (front (n:=2) y)) (back (m:=9+9) y) := by
    have hu : eval y U=scalarScale (back (m:=9+9) y) := by simp only [U,eval_mul,eval_sub,eval_X,(eval y).map_one,scalarScale];rfl
    have hq (i : Fin 9) : eval y (q i)=y (w i)+scalarScale (back (m:=9+9) y)*
        gradientAt F (front (n:=9) (front (n:=2) y)) i := by
      simp only [q,eval_add,eval_mul,eval_X,hu,eval_rename]
      rfl
    funext i
    change eval y (J i)=_
    cases i using Fin.addCases with
    | left j =>
      simp only [J,pairParameter,Fin.append_left]
      fin_cases j <;> simp [a,s,h,front,back]
    | right j =>
      simp only [J,Fin.append_right,pairParameter]
      cases j using Fin.addCases with
      | left i => simp only [Fin.append_left,eval_mul,eval_C,hq,shiftedFrequency];rfl
      | right i => simp only [Fin.append_right,hq,shiftedFrequency];rfl
  have equal : joint (pairIncidence F S)={y | eval y U≠0} ∩ (topTwistChartMap J ⁻¹' S) := by
    ext y
    change (scalarScale _≠0 ∧ _∈S) ↔ (eval y U≠0 ∧ topTwistChartMap J y∈S)
    rw [mapEq]
    simp only [U,eval_mul,eval_sub,(eval y).map_one,eval_X,scalarScale]
    rfl
  rw [equal]
  exact (Fourier.principalCut_complexity U ud).inter (topTwistChart_preimageComplexity J jd cx)

/-- A uniform codimension bound on each nine-frequency slice gives the
projected strata in all eighteen original coordinates, with their scalar
point counts depending on the scalar-fibre dimension. -/
theorem pairIncidence_project (b : ℕ) (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (C : ℝ) (d : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)]
    (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 → ∀ (S : Set (Vec (Alg k) (3+(6+3)))),
    complexity S b → ∀ (j : ℕ), j≤9 →
    (∀ (σ ρ p : Alg k), σ≠0 → codimAtLeast {w : Vec (Alg k) (6+3) | Fin.append ![σ,ρ,p] w∈S} j) →
    ∀ t : ℕ,t≤2 →
    let V := {z | (pairIncidence F S z).Nonempty ∧ affineDim (pairIncidence F S z)=t}
    complexity V d ∧ codimAtLeast V (j-(2-t)) ∧
      ∀ z∈V,CardBound {a : Vec k 2 | geomGrid (pairIncidence F S z) a} (C*residueSize k^t) := by
  obtain ⟨e,inc⟩ := pairIncidence_complexity b
  obtain ⟨C,d,project⟩ := projection (9+9) e
  obtain ⟨_,physical⟩ := physicalSupport b
  refine ⟨C,d,?_⟩
  intro k _ _ _ F cubic S cx j bound slices t ht
  have jointC := inc (Alg k) F cubic S cx
  apply project k (pairIncidence F S) t j jointC ht
  intro a
  by_cases regular : scalarScale a≠0
  · let V := {z : Vec (Alg k) (9+9) | a∈pairIncidence F S z}
    have ca : complexity V ((2+(9+9))+e) := by
      let swap : Fin ((9+9)+2) → Fin (2+(9+9)) := Fin.append (Fin.natAdd 2) (Fin.castAdd (9+9))
      have reorder := (jointC.pullCoordinates swap)
      have slice := reorder.fibre a
      convert slice using 1
      ext z
      have eq : (Fin.append a z) ∘ swap=Fin.append z a := by
        funext i;cases i using Fin.addCases <;> simp [swap]
      change (a∈pairIncidence F S z) ↔ ((Fin.append a z) ∘ swap)∈joint (pairIncidence F S)
      rw [eq]
      simp [joint]
    have dj : dimAtMost V ((9+(9-j):ℕ):ℤ) := by
      apply incidence_dimension_over_head (m:=9) (n:=9) V ca Set.univ
        (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le) (fun _ _ ↦ Set.mem_univ _)
      intro h
      let p := back (m:=6) (n:=3) h 0
      let T := {w : Vec (Alg k) (6+3) | Fin.append ![a 0,a 1,p] w∈S}
      have cp : complexity T b := cx.fibre ![a 0,a 1,p]
      have cs := slices (a 0) (a 1) p (left_ne_zero_of_mul (left_ne_zero_of_mul regular))
      have geom := (physical (Alg k) (scalarScale a • gradientAt F h) T j cp cs).2
      have incl : {w | Fin.append h w∈V} ⊆ shiftedFrequency (scalarScale a • gradientAt F h) ⁻¹' T := by
        intro w hw
        have left : front (n:=9) (Fin.append h w)=h := funext (Fin.append_left h w)
        have right : back (m:=9) (Fin.append h w)=w := funext (Fin.append_right h w)
        change pairParameter F h w a∈S
        simpa only [left,right] using hw.2
      apply dimAtMost_subset incl
      rcases geom with emp|⟨_,dim⟩
      · exact Or.inl emp
      · exact dimAtMost_of_affineDim_le _ dim
    exact Or.inr ⟨by omega,(affineDim_le_of_dimAtMost dj).trans (by exact_mod_cast (show 9+(9-j)≤9+9-j by omega))⟩
  · apply Or.inl
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ regular hz.1

end DimensionGrowth.NineRegular
