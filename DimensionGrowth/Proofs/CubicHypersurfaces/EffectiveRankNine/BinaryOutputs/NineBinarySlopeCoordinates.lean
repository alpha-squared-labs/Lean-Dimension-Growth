/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryOutputMaps
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibrePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! The equation of the actual nine-coordinate quotient on a fixed
projective binary direction. All terms are over the original field. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

def nineBinaryCoordinates {k : Type} (σ : Equiv.Perm (Fin 9)) (t : Vec k 2) (v : Vec k 4)
    (h : Vec k 3) : Vec k 9 := Fin.append (Fin.append t v) h ∘ σ.symm

/-- The three actual heavy coordinates enter affinely, with normal equal
to the three binary quadrics evaluated at the two light coordinates. -/
theorem nineBinaryCoordinates_difference {k : Type} [Field k] [CharZero k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) {w : Vec ℝ 9} (weights : normalWeights G w)
    (σ : Equiv.Perm (Fin 9)) (high : ∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i)))
    (Q : Fin 3 → Poly k 2)
    (output : ∀ i,rename (fun j : Fin 2 ↦ σ (j.castAdd 7)) (Q i)=pderiv (σ (Fin.natAdd 6 i)) G)
    (t : Vec k 2) (v : Vec k 4) (h z : Vec k 3) :
    eval (nineBinaryCoordinates σ t v h) G-eval (nineBinaryCoordinates σ t v z) G=
      (fun i ↦ eval t (Q i)) ⬝ᵥ (h-z) := by
  let top (i : Fin 3) := σ (Fin.natAdd 6 i)
  let point (u : Vec k 3) := nineBinaryCoordinates σ t v u
  have hi (u : Vec k 3) (i : Fin 3) : point u (top i)=u i := by
    simp [point,nineBinaryCoordinates,top]
  have front (u : Vec k 3) (i : Fin 6) : point u (σ (i.castAdd 3))=Fin.append t v i := by
    simp [point,nineBinaryCoordinates]
  have light (j : Fin 2) : point z (σ (j.castAdd 7))=t j := by
    have eq : j.castAdd 7=(j.castAdd 4).castAdd 3 := rfl
    rw [eq,front,Fin.append_left]
  have val (i : Fin 3) : eval (point z) (pderiv (top i) G)=eval t (Q i) := by
    rw [← output i,eval_rename]
    exact congrArg (fun a : Vec k 2 ↦ eval a (Q i)) (funext light)
  have diff := heavyFibre_eval_sub hom weights top (σ.injective.comp (Fin.natAdd_injective 3 6)) high
    (z:=point h) (y:=point z) (by
      intro j out
      obtain ⟨i,rfl⟩ := σ.surjective j
      cases i using Fin.addCases (m:=6) (n:=3) with
      | left i => rw [front,front]
      | right i => exact (out ⟨i,rfl⟩).elim)
  rw [diff]
  simp only [fibrePolarMap,Fintype.linearCombination_apply,smul_eq_C_mul,map_sum,map_mul,eval_C,
    Function.comp_apply,Pi.sub_apply,hi,val,dotProduct]
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm ..)

private def slopeTail {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) (v : Vec k 2) : Vec k 5 →ₗ[k] Vec k 9 where
  toFun x := nineBinaryCoordinates σ (x 0 • v) (Fin.tail x) 0
  map_add' x y := by
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    cases i using Fin.addCases (m:=6) (n:=3) with
    | right i => simp [nineBinaryCoordinates]
    | left i => cases i using Fin.addCases (m:=2) (n:=4) with
      | left i => simp [nineBinaryCoordinates,add_smul]
      | right i => simp [nineBinaryCoordinates,Fin.tail]
  map_smul' a x := by
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    cases i using Fin.addCases (m:=6) (n:=3) with
    | right i => simp [nineBinaryCoordinates]
    | left i => cases i using Fin.addCases (m:=2) (n:=4) with
      | left i => simp [nineBinaryCoordinates,mul_smul]
      | right i => simp [nineBinaryCoordinates,Fin.tail]

/-- On every actual slope over the given field, the quotient equation is
`a² (λ · h) + P(a,m)`, with a nonzero ground-field covector and a
homogeneous cubic in the scalar and the four middle coordinates. -/
theorem nineBinaryHeavyPartials_slopeEquation {k : Type} [Field k] [CharZero k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) {w : Vec ℝ 9} (weights : normalWeights G w)
    (σ : Equiv.Perm (Fin 9)) (high : ∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i)))
    (binary : nineBinaryHeavyPartials G σ) (t : Vec k 2) (nonzero : t≠0) :
    ∃ (normal : Vec k 3) (P : Poly k 5),normal≠0 ∧ P.IsHomogeneous 3 ∧
      ∀ (a : k) (m : Vec k 4) (h : Vec k 3),eval (nineBinaryCoordinates σ (a • t) m h) G=
        a^2*(normal ⬝ᵥ h)+eval (Fin.cons a m) P := by
  obtain ⟨Q,ind,quad,output,_⟩ := nineBinaryHeavyPartials_output hom rank binary
  let L := slopeTail σ t
  let normal (i : Fin 3) := eval t (Q i)
  obtain ⟨scale,nz,_⟩ := binaryQuadricBasis_projective Q quad ind
  refine ⟨normal,linearPullback L G,fun z ↦ nonzero ((nz t).mp z),homogeneous_linearPullback L hom,?_⟩
  intro a m h
  have d := nineBinaryCoordinates_difference hom weights σ high Q output (a • t) m h 0
  have coord : L (Fin.cons a m)=nineBinaryCoordinates σ (a • t) m 0 := by
    change nineBinaryCoordinates σ ((Fin.cons a m : Vec k 5) 0 • t) (Fin.tail (Fin.cons a m : Vec k 5)) 0=_
    simp
  have vec : (fun i ↦ eval (a • t) (Q i))=a^2 • normal := scale a t
  rw [sub_zero,vec,smul_dotProduct,smul_eq_mul] at d
  rw [eval_linearPullback,coord]
  exact sub_eq_iff_eq_add.mp d

end DimensionGrowth
