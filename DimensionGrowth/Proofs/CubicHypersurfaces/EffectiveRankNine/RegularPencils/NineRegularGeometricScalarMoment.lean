/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedScalarStrata
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularVaryingScalars
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseTrace
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! For the common ternary family the three external coordinates can belong
to any finite extension. Fixing those coordinates gives the same fourth
moment over nine frequencies as in the original inverse quadratic phase. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]

theorem geometricScalarTrace (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ) (A : Mat k 6) (B : Fin 6 → Poly k 2)
    (c : Poly k 3) (σ ρ p : E) (ns : σ≠0) (w : Vec E (6+3)) :
    extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w) =
      inverseSum (extendChar ψ) (A.map (algebraMap k E)) (fun i ↦ map (algebraMap k E) (B i))
        (map (algebraMap k E) c) σ ρ p (front (n:=3) w) (back (m:=6) w) := by
  classical
  let η := algebraMap k E
  let η' := algebraMap k (Alg k)
  let g := ι.toRingHom
  let W := extendVec g w
  let Z := scalarFamily A B c
  let z := Fin.append ![ι σ,ι ρ,ι p] W
  have param : extendVec g (Fin.append ![σ,ρ,p] w)=z := by
    funext i
    cases i using Fin.addCases with
    | left j =>
      change ι (Fin.append ![σ,ρ,p] w (j.castAdd 9))=Fin.append _ _ (j.castAdd 9)
      rw [Fin.append_left,Fin.append_left];fin_cases j <;> rfl
    | right j => exact (congrArg ι (Fin.append_right ![σ,ρ,p] w j)).trans (Fin.append_right ![ι σ,ι ρ,ι p] W j).symm
  have co : g.comp η=η' := RingHom.ext ι.commutes
  have inv (u : E) : geometricValue ι (ι u)=u := Function.leftInverse_invFun ι.injective u
  have ns' : ι σ≠0 := (map_ne_zero ι).mpr ns
  unfold extensionSum inverseSum phaseSum
  apply Finset.sum_congr rfl
  intro t _
  let x := extendVec g t
  have vals := scalarValues A B c (ι σ) (ι ρ) (ι p) W x ns'
  have mask : x∈Z.domain z ↔ momentMask ρ p t := by
    refine vals.1.trans ?_
    have mv := map_ne_zero ι (a:=t 0*(t 0-ρ*p)*(t 0+(1-ρ)*p))
    change ι (t 0)*(ι (t 0)-ι ρ*ι p)*(ι (t 0)+(1-ι ρ)*ι p)≠0 ↔ _
    simpa only [momentMask,map_mul,map_add,map_sub,map_one] using mv
  rw [show extendVec ι.toRingHom (Fin.append ![σ,ρ,p] w)=z from param]
  rw [show extendVec ι.toRingHom t∈(scalarFamily A B c).domain z ↔ momentMask ρ p t from mask]
  change (if momentMask ρ p t then _ else 0)=(if momentMask ρ p t then _ else 0)
  split_ifs with keep
  · have unit : geometricValue ι (1:Alg k)=1 := (congrArg (geometricValue ι) ι.map_one.symm).trans (inv 1)
    change (quadraticChar E (geometricValue ι 1):ℂ)*extendChar ψ (geometricValue ι (Z.value z x))=_
    rw [unit,map_one,Int.cast_one,one_mul]
    apply congrArg (extendChar (E:=E) ψ)
    have mapped := scalar_map (RingHom.id E) g (A.map η) (fun j ↦ map η (B j)) (map η c)
      σ (front (n:=3) w) (back (m:=6) w) t
    have actual := vals.2 (vals.1.mp (mask.mpr keep))
    have ev {n : ℕ} (P : Poly k n) (v : Vec (Alg k) n) :
        eval₂Hom g v (map η P)=eval₂Hom η' v P := by
      rw [MvPolynomial.eval₂Hom_map_hom,co]
    rw [show g.comp (RingHom.id E)=g from RingHom.comp_id g] at mapped
    simp only [ev] at mapped
    have matrix : (A.map η).map g=A.map η' := by ext i j;exact ι.commutes _
    change Z.value z x=_ at actual
    rw [←matrix] at actual
    apply (congrArg (geometricValue ι) actual).trans
    apply (congrArg (geometricValue ι) _).trans (inv _)
    simp only [Matrix.map_map,Function.comp_def,η',η,g,W,x,extendVec,front,back,
      RingHom.id_apply,coe_eval₂Hom,eval₂_id] at mapped ⊢
    exact mapped.symm
  · rfl

/-- Uniform fourth moment on each extension-rational slice of the geometric
family, with constant 19 and exponent 15 independently of the three fixed coordinates. -/
theorem geometricScalarMoment [Fintype k] (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0) (B : Fin 6 → Poly k 2)
    (hb : ∀ i,(B i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range B)))
    (c : Poly k 3) (σ ρ p : E) (ns : σ≠0) :
    ∑ w : Vec E (6+3), ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4 ≤
      19*residueSize E^15 := by
  let η := algebraMap k E
  have oddE : ringChar E≠2 := (Algebra.ringChar_eq k E) ▸ odd
  have ntE : extendChar (E:=E) ψ≠1 := BettiPhaseGraph.descendedTraceCharacter_nontrivial ψ nt
  have est := twoOutputMoment_baseField inverseDifference (extendChar ψ) (A.map η) (fun j ↦ map η (B j))
    (map η c) σ ρ p oddE ntE ns (sym.map η)
    (fun z ↦ (map_ne_zero η).mpr det ((η.map_det A).trans z)) (fun j ↦ (hb j).map η)
    (binaryMomentRows_extensionRank η B (binaryMomentRows_rank B hb rank))
  rw [←(Fin.appendEquiv (α:=E) 6 3).sum_comp,Fintype.sum_prod_type]
  apply le_trans (le_of_eq ?_) est
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [geometricScalarTrace ι ψ A B c σ ρ p ns]
  change ‖inverseSum _ _ _ _ _ _ _ (front (n:=3) (Fin.append v l)) (back (m:=6) (Fin.append v l))‖^4=_
  rw [show front (Fin.append v l)=v from funext (Fin.append_left v l),
    show back (Fin.append v l)=l from funext (Fin.append_right v l)]

/-- On regular scalar pairs the displayed `Claim.twoOutputMoment` input works over the field
of the pair. Its other, excluded scalar fibres have the same estimate by
the elementary inverse-difference calculation. -/
theorem geometricScalarMoment_of_input (moment : Claim.twoOutputMoment) :
    ∃ C : ℝ, 0≤C ∧ ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
      [Algebra k E] [FiniteDimensional k E] (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
      ∀ (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ B : Fin 6 → Poly k 2,(∀ i,(B i).IsHomogeneous 2) →
      2≤finrank k (Submodule.span k (Set.range B)) → ∀ c : Poly k 3,c.IsHomogeneous 3 → ∀ σ ρ p : E, σ≠0 →
      ∑ w : Vec E (6+3), ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4 ≤ C*residueSize E^15 := by
  obtain ⟨p₀,C,estimate⟩ := moment
  refine ⟨max 19 C,(by norm_num : (0:ℝ)≤19).trans (le_max_left ..),?_⟩
  intro k E _ _ _ _ _ _ ι ψ nt odd A sym det B hb rank c hc σ ρ p ns
  have positive : 0≤residueSize E^15 := pow_nonneg (Nat.cast_nonneg (Fintype.card E)) _
  by_cases use : p₀<ringChar E ∧ σ*ρ*(1-ρ)≠0
  · let η := algebraMap k E
    let ψE := extendChar (E:=E) ψ
    have ntE : ψE≠1 := BettiPhaseGraph.descendedTraceCharacter_nontrivial ψ nt
    let D := fun i ↦ map η (B i)
    have columns := binaryMomentRows_extensionRank η B (binaryMomentRows_rank B hb rank)
    have rk := quadricZeroCentre_binaryColumn_rank D
    rw [finrank_range_mulVecLin] at rk
    have est := estimate E use.1 ψE (A.map η) D (map η c) σ ρ p ntE (sym.map η)
      (fun h ↦ (map_ne_zero η).mpr det ((η.map_det A).trans h)) use.2 (fun i ↦ (hb i).map η)
      (hc.map η) (columns.trans rk) E
    have char : extendChar (E:=E) ψE=ψE  := by ext a; simp [extendChar]
    simp only [char,Algebra.algebraMap_self, MvPolynomial.map_id,RingHom.id_apply] at est
    apply le_trans _ (est.trans (mul_le_mul_of_nonneg_right (le_max_right ..) positive))
    rw [←(Fin.appendEquiv (α:=E) 6 3).sum_comp,Fintype.sum_prod_type]
    apply le_of_eq
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [geometricScalarTrace ι ψ A B c σ ρ p ns]
    change ‖inverseSum _ _ _ _ _ _ _ (front (n:=3) (Fin.append v l)) (back (m:=6) (Fin.append v l))‖^4=_
    rw [show front (Fin.append v l)=v from funext (Fin.append_left v l),
      show back (Fin.append v l)=l from funext (Fin.append_right v l)]
    rfl
  · exact (geometricScalarMoment ι ψ nt odd A sym det B hb rank c σ ρ p ns).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) positive)

end DimensionGrowth.NineRegular
