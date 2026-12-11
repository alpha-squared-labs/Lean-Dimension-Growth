/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid

/-! On each fixed nonopposite scalar pair the shift is free. At a fixed
shift the two normal frequencies and the two centre parameters are free,
and the remaining tangential frequency is read from r principal columns. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] [IsAlgClosed k] {N r : ℕ}

/-- Each nonempty scalar slice has codimension at least N-r-2 in the
original displacement and frequency space, uniformly over the geometric field. -/
theorem columnScalarFibre_codimension (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2))
    (hom : F.IsHomogeneous 3) (a : Vec k 2) :
    codimAtLeast {z | a∈columnScalarFibre P I F z} (N-(r+2)) := by
  let n := N+2
  let σ := a 0+a 1
  let S := {z | a∈columnScalarFibre P I F z}
  by_cases ns : σ≠0
  swap
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ns hz.1)
  by_cases many : r+2≤N
  swap
  · exact Or.inr ⟨by omega,by rw [show N-(r+2)=0 by omega,Nat.sub_zero]; exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  obtain ⟨b,cx⟩ := columnScalarFibre_complexity N r
  let J : Fin ((n+n)+2) → Poly k (n+n) := Fin.append X (C ∘ a)
  have value (z : Vec k (n+n)) : topTwistChartMap J z=Fin.append z a := by
    funext i;cases i using Fin.addCases <;> simp [J,topTwistChartMap]
  have eq : topTwistChartMap J ⁻¹' joint (columnScalarFibre P I F)=S := by
    ext z
    rw [Set.mem_preimage,value]
    simp [joint,S]
    rfl
  have small := eq ▸ topTwistChart_preimageComplexity J (D:=1) (fun i ↦ by cases i using Fin.addCases <;> simp [J]) (cx k P I F hom)
  have ds := incidence_dimension_over_head (a:=n) (d:=(r+2)+2) S small Set.univ
    (Or.inr ⟨n,affineDim_univ n,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _) (by
    intro h
    let v := front (m:=N) (n:=2) (gradientAt F h)
    let y (i : Fin r) : Poly k ((r+2)+2) := X ((i.castAdd 2).castAdd 2)
    let t (i : Fin 2) : Poly k ((r+2)+2) := X ((i.natAdd r).castAdd 2)
    let l (i : Fin 2) : Poly k ((r+2)+2) := X (i.natAdd (r+2))
    let q (i : Fin N) := C σ⁻¹*(frequencyColumnPoly P I t y (C (σ^2)) i-C (a 0*a 1*v i))
    let Q := Fin.append q l
    apply dimAtMost_subset (T:=parametrizedImage (Set.univ : Set (Vec k (r+2))) Q)
    · intro w hw
      obtain ⟨_,t',y',freq⟩ := hw
      change σ • front (m:=N) (n:=2) (back (m:=n) (Fin.append h w))+(a 0*a 1) •
        front (m:=N) (n:=2) (gradientAt F (front (n:=n) (Fin.append h w)))=frequencyColumn P I t' y' (σ^2) at freq
      rw [show back (m:=n) (Fin.append h w)=w from funext (Fin.append_right h w),
        show front (n:=n) (Fin.append h w)=h from funext (Fin.append_left h w)] at freq
      let b := Fin.append y' t'
      let c := back (m:=N) (n:=2) w
      let z := Fin.append b c
      have atT : (eval z) ∘ t=t' := funext fun i ↦
        (eval_X _).trans ((Fin.append_left b c (i.natAdd r)).trans (Fin.append_right y' t' i))
      have atY : (eval z) ∘ y=y' := funext fun i ↦
        (eval_X _).trans ((Fin.append_left b c (i.castAdd 2)).trans (Fin.append_left y' t' i))
      refine ⟨b,Set.mem_univ _,c,funext fun i ↦ ?_⟩
      cases i using Fin.addCases (m:=N) (n:=2) with
      | left i =>
        change eval z (Q (i.castAdd 2))=w (i.castAdd 2)
        simp only [Q,Fin.append_left,q,map_mul,eval_C,map_sub,frequencyColumn_eval,atT,atY,←freq]
        change σ⁻¹*(σ*w (i.castAdd 2)+a 0*a 1*v i-a 0*a 1*v i)=w (i.castAdd 2)
        field_simp
        ring
      | right j =>
        change eval z (Q (j.natAdd N))=w (j.natAdd N)
        simp only [Q,Fin.append_right,l,eval_X]
        exact Fin.append_right b c j
    · exact dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension (Set.univ : Set (Vec k (r+2))) Q).trans
        (by rw [affineDim_univ];push_cast;rfl)))
  refine Or.inr ⟨by omega,?_⟩
  rw [show (N+2)+(N+2)-(N-(r+2))=n+((r+2)+2) by dsimp [n];omega]
  exact affineDim_le_of_dimAtMost ds

end DimensionGrowth.MovingRadical
