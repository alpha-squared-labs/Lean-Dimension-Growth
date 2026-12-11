/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCentreColumns
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Fixed-scalar compatibility in the count for pencils with moving radicals. The r principal columns and
the two normal centre coordinates parameterize the allowed tangential
frequencies. This costs at least N-r-2 conditions on every scalar slice. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r : ℕ}

private def columnFamily (P : Pencil k N) (I : Fin r ↪ Fin N) : Set (Vec k (N+1)) :=
  {z | ∃ t y,front (m:=N) (n:=1) z=frequencyColumn P I t y (z (Fin.last N))}

private theorem columnFamily_complexity (N r : ℕ) : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k]
    (P : Pencil k N) (I : Fin r ↪ Fin N),complexity (columnFamily P I) b := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity (r+2) 1 (N+1) ((r+2)+0+1) 3
  refine ⟨b,?_⟩
  intro k _ _ P I
  let y (i : Fin r) := (X ((i.castAdd 2).castAdd 1) : Poly k ((r+2)+1))
  let t (i : Fin 2) := (X ((i.natAdd r).castAdd 1) : Poly k ((r+2)+1))
  let s : Poly k ((r+2)+1) := X (Fin.last (r+2))
  let J := Fin.snoc (α:=fun _ ↦ Poly k ((r+2)+1)) (frequencyColumnPoly P I t y s) s
  let U : Chart k (r+2) := ⟨[],[]⟩
  have univ : U.carrier=Set.univ := by ext; simp [U,Chart.carrier]
  have cu : U.bounded 0 := by simp [U,Chart.bounded]
  have deg (i) : (J i).totalDegree≤3 := by
    cases i using Fin.lastCases with
    | last => simp [J,s]
    | cast i => rw [show J i.castSucc=frequencyColumnPoly P I t y s i from Fin.snoc_castSucc ..]
                exact frequencyColumn_degree P I t y s (fun _ ↦ (totalDegree_X _).le) (fun _ ↦ (totalDegree_X _).le) (totalDegree_X _).le _
  have val (v : Vec k (r+2)) (u : Vec k 1) :
      (fun i ↦ eval (Fin.append v u) (J i))=Fin.snoc (α:=fun _ ↦ k) (frequencyColumn P I (back v) (front v) (u 0)) (u 0) := by
    have last : Fin.append v u (Fin.last (r+2))=u 0 := Fin.append_right v u 0
    funext i; cases i using Fin.lastCases with
    | last => simp [J,s,last]
    | cast i => simp only [J,Fin.snoc_castSucc,frequencyColumn_eval]
                rw [show eval (Fin.append v u) ∘ t=back v from funext (fun j ↦ (eval_X _).trans (Fin.append_left v u (j.natAdd r))),
                  show eval (Fin.append v u) ∘ y=front v from funext (fun j ↦ (eval_X _).trans (Fin.append_left v u (j.castAdd 2))),
                  show eval (Fin.append v u) s=u 0 from (eval_X _).trans last]
  have eq : columnFamily P I=parametrizedImage U.carrier J := by
    ext z;constructor
    · rintro ⟨t',y',on⟩
      let v := Fin.append y' t'
      let u : Vec k 1 := ![z (Fin.last N)]
      refine ⟨v,by rw [univ];trivial,u,?_⟩
      rw [val,show back (m:=r) v=t' from funext (Fin.append_right y' t'),show front (n:=2) v=y' from funext (Fin.append_left y' t')]
      change Fin.snoc (α:=fun _ ↦ k) (frequencyColumn P I t' y' (z (Fin.last N))) (z (Fin.last N))=z
      rw [←on];exact Fin.snoc_init_self z
    · rintro ⟨v,_,u,rfl⟩
      rw [val]
      refine ⟨back v,front v,?_⟩
      simp only [Fin.snoc_last];funext i;exact Fin.snoc_castSucc ..
  rw [eq]; exact images k _ J (Chart.complexity_carrier cu) deg

@[expose] def columnScalarFibre (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2))
    (z : Vec k ((N+2)+(N+2))) : Set (Vec k 2) :=
  {a | let σ := a 0+a 1; σ≠0 ∧ ∃ t y,
    σ • front (m:=N) (n:=2) (back (m:=N+2) z)+(a 0*a 1) • front (m:=N) (n:=2) (gradientAt F (front (n:=N+2) z))=
      frequencyColumn P I t y (σ^2)}

/-- Clearing the scalar denominator yields a bounded polynomial pullback of
the column family jointly in the shift, frequency and the two scalars. -/
theorem columnScalarFibre_complexity (N r : ℕ) : ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k]
    (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 → complexity (joint (columnScalarFibre P I F)) B := by
  let n := N+2
  let m := (n+n)+2
  obtain ⟨b,family⟩ := columnFamily_complexity N r
  let c := m+b+b*4
  let d := m+1+1
  refine ⟨d+c+d*c,?_⟩
  intro k _ _ P I F hom
  let h (i : Fin n) := (i.castAdd n).castAdd 2
  let w (i : Fin N) := ((i.castAdd 2).natAdd n).castAdd 2
  let a (i : Fin 2) : Poly k m := X (i.natAdd (n+n))
  let σ := a 0+a 1
  let y (i : Fin N) : Poly k m := σ*X (w i)+(a 0*a 1)*rename h (pderiv (i.castAdd 2) F)
  let J := Fin.snoc (α:=fun _ ↦ Poly k m) y (σ^2)
  have ds : σ.totalDegree≤1 := (totalDegree_add ..).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have dy (i) : (y i).totalDegree≤4 := by
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add ds (totalDegree_X _).le).trans (by decide))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le))
        ((totalDegree_rename_le ..).trans (show (pderiv (i.castAdd 2) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
  have deg (i) : (J i).totalDegree≤4 := by
    cases i using Fin.lastCases with
    | last => rw [show J (Fin.last N)=σ^2 from Fin.snoc_last ..];exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left 2 ds).trans (by decide))
    | cast j => rw [show J j.castSucc=y j from Fin.snoc_castSucc ..];exact dy j
  let U : Chart k m := ⟨[],[σ]⟩
  have cu : U.bounded 1 := by simpa [U,Chart.bounded] using ds
  have eq : joint (columnScalarFibre P I F)=U.carrier ∩ topTwistChartMap J ⁻¹' columnFamily P I := by
    ext z
    let v := front (m:=n+n) (n:=2) z
    let aa := back (m:=n+n) (n:=2) z
    let g := front (m:=N) (n:=2) (gradientAt F (front (n:=n) v))
    let l := front (m:=N) (n:=2) (back (m:=n) v)
    have den : eval z σ=aa 0+aa 1 := by simp [σ,a,aa,back]
    have read (i) : eval z (y i)=( (aa 0+aa 1) • l+(aa 0*aa 1) • g) i := by
      simp only [y,map_add,map_mul,den,a,eval_X,eval_rename];rfl
    have first : front (m:=N) (n:=1) (topTwistChartMap J z)=(aa 0+aa 1) • l+(aa 0*aa 1) • g := funext fun i ↦
      (congrArg (eval z) (show J i.castSucc=y i from Fin.snoc_castSucc ..)).trans (read i)
    have last : topTwistChartMap J z (Fin.last N)=(aa 0+aa 1)^2 := by simp [topTwistChartMap,J,den]
    change (aa 0+aa 1≠0 ∧ ∃ t y,(aa 0+aa 1) • l+(aa 0*aa 1) • g=frequencyColumn P I t y ((aa 0+aa 1)^2)) ↔
      z∈U.carrier ∧ ∃ t y,front (m:=N) (n:=1) (topTwistChartMap J z)=frequencyColumn P I t y (topTwistChartMap J z (Fin.last N))
    have test : z∈U.carrier ↔ aa 0+aa 1≠0 := by
      change ((∀ f∈([] : List (Poly k m)),eval z f=0) ∧ (∀ f∈[σ],eval z f≠0)) ↔ _
      simp [den]
    rw [test,first,last]
  rw [eq]; exact (Chart.complexity_carrier cu).inter (topTwistChart_preimageComplexity J deg (family k P I))

end DimensionGrowth.MovingRadical
