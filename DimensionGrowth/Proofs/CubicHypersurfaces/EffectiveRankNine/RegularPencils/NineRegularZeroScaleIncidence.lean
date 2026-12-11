/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroOutputSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! The scalar scales compatible with a binary output at zero centre.
The incidence is cut out over the geometric field, retaining the original
fifteen displacement and tangential-frequency coordinates. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K]

/-- The open normal displacement and the actual affine line of outputs. -/
@[expose] def outputScales (D : Fin 6 → Poly K 9) (Q : Fin 6 → Poly K 2)
    (a : Vec K (9+6)) : Set (Vec K 1) :=
  let h : Vec K 9 := front a
  let v : Vec K 6 := back a
  {u | (back (m:=6) (n:=3) h) 0≠0 ∧ ∃ z : Vec K 2,v+u 0 • (fun i ↦ eval h (D i))=fun i ↦ eval z (Q i)}

/-- Uniform complexity of all scalar fibres at once. -/
theorem outputScales_complexity : ∃ b : ℕ,∀ (K : Type) [Field K] [IsAlgClosed K]
    (D : Fin 6 → Poly K 9) (Q : Fin 6 → Poly K 2),
    (∀ i,(D i).totalDegree≤2) → (∀ i,(Q i).totalDegree≤2) →
    complexity {x : Vec K ((9+6)+1) | back (m:=15) x∈outputScales D Q (front x)} b := by
  obtain ⟨a,image⟩ := parametrizedImage_complexity 2 0 6 3 2
  let b₁ := 16+(1+1)+1
  let b₂ := 16+a+a*3
  refine ⟨b₁+b₂+b₁*b₂,?_⟩
  intro K _ _ D Q d q
  let n := (9+6)+1
  let U : Chart K 2 := ⟨[],[]⟩
  have whole : complexity (Set.univ : Set (Vec K 2)) 3 :=
    ⟨by decide,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩
  let G (i : Fin 6) : Poly K (2+0) := rename (Fin.castAdd 0) (Q i)
  let E := parametrizedImage (Set.univ : Set (Vec K 2)) G
  have cx : complexity E a := image K _ _ whole (fun i ↦ (totalDegree_rename_le ..).trans (q i))
  have member (w : Vec K 6) : w∈E ↔ ∃ z : Vec K 2,w=fun i ↦ eval z (Q i) := by
    have ev (z : Vec K 2) (t : Vec K 0) (i : Fin 6) : eval (Fin.append z t) (G i)=eval z (Q i) := by
      dsimp only [G]
      rw [eval_rename,show Fin.append z t ∘ Fin.castAdd 0=z from funext (Fin.append_left z t)]
    constructor
    · rintro ⟨z,_,t,rfl⟩;exact ⟨z,funext (ev z t)⟩
    · rintro ⟨z,rfl⟩;exact ⟨z,Set.mem_univ _,Fin.elim0,funext (ev z _)⟩
  let h (i : Fin 9) : Fin n := (i.castAdd 6).castAdd 1
  let u : Fin n := (0:Fin 1).natAdd 15
  let Y : Poly K n := X (h ((0:Fin 3).natAdd 6))
  let J (i : Fin 6) : Poly K n := X ((i.natAdd 9).castAdd 1)+X u*rename h (D i)
  have jd (i) : (J i).totalDegree≤3 := (totalDegree_add ..).trans (max_le (by simp)
    ((totalDegree_mul ..).trans (by have := (totalDegree_rename_le h (D i)).trans (d i);rw [totalDegree_X];omega)))
  have eq : {x : Vec K ((9+6)+1) | back (m:=15) x∈outputScales D Q (front x)} =
      {x | eval x Y≠0} ∩ (topTwistChartMap J ⁻¹' E) := by
    ext x
    change (_ ∧ _) ↔ (eval x Y≠0 ∧ topTwistChartMap J x∈E)
    rw [member]
    have val : topTwistChartMap J x=back (m:=9) (front (n:=1) x)+(back (m:=15) x) 0 •
        (fun i ↦ eval (front (n:=6) (front (n:=1) x)) (D i)) := by
      funext i
      change eval x (J i)=_
      simp only [J,eval_add,eval_mul,eval_X]
      rw [eval_rename];rfl
    rw [val,show eval x Y=x (h ((0:Fin 3).natAdd 6)) from eval_X ..]
    rfl
  rw [eq]
  exact (Fourier.principalCut_complexity Y (by simp [Y] : Y.totalDegree≤1)).inter (topTwistChart_preimageComplexity J jd cx)

end DimensionGrowth.NineRegular
