/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedGroundIsotropic
import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueExtensions
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! Uniformity over the original finite field when the smooth isotropic
direction on y=0 is only defined over the algebraic closure. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
open Deligne

theorem quadricSignedLevelSum_geometricIsotropic (D : ℕ) : ∃ (K : ℕ) (p : ℕ),
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4),Q.IsHomogeneous 2 → P.totalDegree≤D →
    ∀ (g h : Vec (Alg k) 3),g 0=0 → eval g (geometric Q)=0 →
    eval (h+g) (geometric Q)≠eval h (geometric Q) →
    ∀ (μ u d : k) (ψ : AddChar k ℂ),ψ≠1 →
    ‖quadricSignedLevelSum (Q-C μ) P u d ψ‖≤K*residueSize k^(3/2:ℝ) := by
  obtain ⟨A,p,ap,split⟩ := quadricSignedLevelSum_groundIsotropic D
  obtain ⟨K,t,descend⟩ := quadricSignedLevelSum_of_splitGrowth D
  refine ⟨K,max t (max p 2),?_⟩
  intro k _ _ high Q P hom deg g h first iso smooth μ u d ψ nt
  let z : Vec (Alg k) 6 := Fin.append g h
  let F := parameterResidueField z
  let m := finrank k F
  have nz : Q-C μ≠0 := by
    intro vanish
    apply smooth
    simp only [sub_eq_zero.mp vanish,geometric,map_C,eval_C]
  apply descend k ((le_max_left ..).trans_lt high) (Q-C μ) P u d
    ((totalDegree_sub ..).trans (max_le hom.totalDegree_le (by simp))) nz deg ψ nt m (finrank_pos (R:=k) (M:=F)) 1 A ap.le
  intro r hr
  obtain ⟨E,x,lift,_,sz⟩ := topWeightExtension_of_residueDegree z r hr
  let L := E.carrier
  let j := E.embedding
  let φ := algebraMap k L
  let Q' := MvPolynomial.map φ Q
  let P' := MvPolynomial.map φ P
  have degree : finrank k L=m*r := by
    apply Nat.pow_right_injective (Fintype.one_lt_card (α:=k))
    have tower : Fintype.card L=Fintype.card F^r := by
      change (Fintype.card L:ℝ)=(Fintype.card F:ℝ)^r at sz
      exact_mod_cast sz
    calc
      _ = Fintype.card L := Module.card_eq_pow_finrank.symm
      _ = Fintype.card F^r := tower
      _ = _ := by change Fintype.card F^r=Fintype.card k^(m*r);rw [Module.card_eq_pow_finrank (K:=k) (V:=F),pow_mul]
  refine ⟨E.carrier,inferInstance,inferInstance,inferInstance,E.embedding,degree,?_⟩
  have cp : 2 < ringChar L := ((le_max_right ..).trans (le_max_right ..)).trans_lt (high.trans_eq (Algebra.ringChar_eq k L))
  let _ : NeZero (2:L) := ⟨Ring.two_ne_zero (by omega)⟩
  let g' := front (m:=3) (n:=3) x
  let h' := back (m:=3) (n:=3) x
  have extg : extendVec j.toRingHom g'=g := funext fun i ↦
    (congrFun lift (i.castAdd 3)).trans (Fin.append_left g h i)
  have exth : extendVec j.toRingHom h'=h := funext fun i ↦
    (congrFun lift (i.natAdd 3)).trans (Fin.append_right g h i)
  have ev (v : Vec L 3) : j (eval v Q')=eval (extendVec j.toRingHom v) (geometric Q) := by
    have mp : MvPolynomial.map j.toRingHom Q'=geometric Q := by
      rw [show Q'=MvPolynomial.map φ Q from rfl,MvPolynomial.map_map]
      exact congrArg (fun f : k →+* Alg k ↦ MvPolynomial.map f Q) (RingHom.ext j.commutes)
    rw [←mp]
    exact MvPolynomial.map_eval j.toRingHom v Q'
  have g0 : g' 0=0 := j.injective ((congrFun extg 0).trans (first.trans j.map_zero.symm))
  have ig : eval g' Q'=0 := j.injective ((ev g').trans (extg ▸ iso.trans j.map_zero.symm))
  have sg : eval (h'+g') Q'≠eval h' Q' := by
    intro eq
    apply smooth
    have value := congrArg j eq
    have add : extendVec j.toRingHom (h'+g')=h+g := by
      funext i
      exact (j.map_add (h' i) (g' i)).trans (congrArg₂ (·+·) (congrFun exth i) (congrFun extg i))
    simpa only [ev,add,exth] using value
  have pd : P'.totalDegree≤D := by simpa only [P',φ,totalDegree,support_map_of_injective _ (algebraMap k L).injective] using deg
  have out := split L (((le_max_left ..).trans (le_max_right ..)).trans_lt (high.trans_eq (Algebra.ringChar_eq k L)))
    Q' P' (hom.map φ) pd g' h' g0 ig sg (φ μ) (φ u) (φ d) (extendChar ψ) (BettiPhaseGraph.descendedTraceCharacter_nontrivial ψ nt)
  have card : residueSize L=residueSize k^(m*r) := by
    unfold residueSize
    rw [Module.card_eq_pow_finrank (K:=k) (V:=L),degree,Nat.cast_pow]
  have nn : 0≤residueSize k := Nat.cast_nonneg _
  rw [card,←Real.rpow_natCast_mul nn,mul_comm ((m*r:ℕ):ℝ),Real.rpow_mul_natCast nn] at out
  simpa only [map_sub,map_C] using out

end DimensionGrowth
