/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularTopVanishing
import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierPrincipalOpenConstantRanks

/-! A common ground-field phase for all geometric pairs of scalars,
normal displacements and nine geometric frequencies. Its restriction at
every ground-field regular pair is the original fixed-scalar phase. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k]

private abbrev scalarEntry (i : Fin 3) : Fin (3+(6+3)+3) := (i.castAdd 9).castAdd 3
private abbrev tangentEntry (i : Fin 6) : Fin (3+(6+3)+3) := ((i.castAdd 3).natAdd 3).castAdd 3
private abbrev normalEntry (i : Fin 3) : Fin (3+(6+3)+3) := ((i.natAdd 6).natAdd 3).castAdd 3
private abbrev sourceEntry (i : Fin 3) : Fin (3+(6+3)+3) := i.natAdd (3+9)

private def scalarMaskPoly : Poly k (3+(6+3)+3) :=
  let s := X (scalarEntry 0)
  let ρ := X (scalarEntry 1)
  let p := X (scalarEntry 2)
  let y := X (sourceEntry 0)
  s*y*(y-ρ*p)*(y+(1-ρ)*p)

private def scalarDenominator : Poly k (3+(6+3)+3) := X (scalarEntry 0)*X (sourceEntry 0)

private def scalarNumerator (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) : Poly k (3+(6+3)+3) :=
  let s := X (scalarEntry 0)
  let h (i : Fin 6) := s * rename (fun j : Fin 2 ↦ sourceEntry j.succ) (B i) + X (tangentEntry i)
  (s * rename sourceEntry c + ∑ i,X (normalEntry i)*X (sourceEntry i))*scalarDenominator -
    ∑ i,h i*∑ j,C (A i j)*h j

/-- The first three parameters are σ, ρ and the centre displacement p.
The last nine are the translated tangential and normal frequencies. -/
def scalarFamily (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) : Phase k (3+(6+3)) 3 where
  domain z := {t | eval₂Hom (algebraMap k (Alg k)) (Fin.append z t) scalarMaskPoly≠0}
  value z t := eval₂Hom (algebraMap k (Alg k)) (Fin.append z t) (scalarNumerator A B c) /
    eval₂Hom (algebraMap k (Alg k)) (Fin.append z t) scalarDenominator

theorem scalarValues (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ ρ p : Alg k) (w : Vec (Alg k) (6+3)) (t : Vec (Alg k) 3) (ns : σ≠0) :
    let z := Fin.append ![σ,ρ,p] w
    let Z := scalarFamily A B c
    let η := algebraMap k (Alg k)
    (t∈Z.domain z ↔ momentMask ρ p t) ∧ (momentMask ρ p t →
      Z.value z t=σ*eval₂Hom η t c+dot (back (m:=6) w) t-
        quad (A.map η) (fun i ↦ σ*eval₂Hom η ![t 1,t 2] (B i)+front (n:=3) w i)/(σ*t 0)) := by
  intro z Z η
  let y := Fin.append z t
  have sc (i : Fin 3) : y (scalarEntry i)=![σ,ρ,p] i :=
    (Fin.append_left z t _).trans (Fin.append_left ![σ,ρ,p] w i)
  have nr (i : Fin 3) : y (normalEntry i)=back (m:=6) w i :=
    (Fin.append_left z t _).trans (Fin.append_right ![σ,ρ,p] w _)
  have tg (i : Fin 6) : y (tangentEntry i)=front (n:=3) w i :=
    (Fin.append_left z t _).trans (Fin.append_right ![σ,ρ,p] w _)
  have tail (i : Fin 3) : y (sourceEntry i)=t i := Fin.append_right z t i
  have bin : y ∘ (fun j : Fin 2 ↦ sourceEntry j.succ)=![t 1,t 2] := by funext i;fin_cases i <;> exact tail _
  have cub : y ∘ sourceEntry=t := funext tail
  constructor
  · change eval₂Hom η y scalarMaskPoly≠0 ↔ _
    simp [scalarMaskPoly,sc,tail,momentMask,ns]
  · intro keep
    have ny : t 0≠0 := fun zero ↦ keep (by simp [zero])
    change eval₂Hom η y (scalarNumerator A B c)/eval₂Hom η y scalarDenominator=_
    let ev : Poly k (3+(6+3)+3) →+* Alg k := eval₂Hom η y
    have plus (u v : Poly k (3+(6+3)+3)) : ev (u+v)=ev u+ev v := ev.map_add u v
    have minus (u v : Poly k (3+(6+3)+3)) : ev (u-v)=ev u-ev v := map_sub ev u v
    have times (u v : Poly k (3+(6+3)+3)) : ev (u*v)=ev u*ev v := ev.map_mul u v
    have sums {n : ℕ} (f : Fin n → Poly k (3+(6+3)+3)) : ev (∑ i,f i)=∑ i,ev (f i) :=
      map_sum ev f Finset.univ
    change ev (scalarNumerator A B c)/ev scalarDenominator=_
    simp only [scalarNumerator,scalarDenominator,plus,minus,times,sums,ev,eval₂Hom_X',eval₂Hom_C,
      eval₂Hom_rename,cub,bin,sc,nr,tg,tail,Matrix.cons_val_zero]
    change ((σ * eval₂Hom η t c+dot (back (m:=6) w) t)*(σ*t 0)-_)/(σ*t 0)=_
    rw [sub_div,mul_div_cancel_right₀ _ (mul_ne_zero ns ny)]
    simp only [quad,dot,Matrix.mulVec,dotProduct,Matrix.map_apply]

theorem scalarFamily_definedOver (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) :
    (scalarFamily A B c).definedOver := by
  intro g z t
  have perm (P : Poly k (3+(6+3)+3)) :
      eval₂Hom (algebraMap k (Alg k)) (Fin.append (extendVec g.toRingHom z) (extendVec g.toRingHom t)) P =
      g (eval₂Hom (algebraMap k (Alg k)) (Fin.append z t) P) := by
    change _=g.toRingHom _
    rw [MvPolynomial.map_eval₂Hom]
    have id : g.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) := RingHom.ext g.commutes
    rw [id]
    apply congrArg (fun u ↦ eval₂Hom (algebraMap k (Alg k)) u P)
    funext i
    cases i using Fin.addCases <;> simp [extendVec]
  refine ⟨?_,fun _ ↦ ⟨?_,(map_one g).symm⟩⟩
  · change _≠0 ↔ _≠0
    rw [perm,map_ne_zero_iff _ g.injective]
  · change _/_=g (_/_)
    rw [perm,perm,map_div₀]

theorem scalarFamily_bounded (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3) : (scalarFamily A B c).bounded 16 := by
  let K := Alg k
  let Z := scalarFamily A B c
  let D := geometric (scalarMaskPoly (k:=k))
  let Q := geometric (scalarDenominator (k:=k))
  let N := geometric (scalarNumerator A B c)
  let W := {x : Vec K (3+(6+3)+3) | eval x D≠0}
  have deg (P : Poly k (3+9+3)) : (geometric P).totalDegree=P.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have degD : D.totalDegree≤6 := by
    rw [show D=geometric scalarMaskPoly from rfl,deg]
    let ρ : Poly k (3+9+3) := X (scalarEntry 1)
    let p : Poly k (3+9+3) := X (scalarEntry 2)
    let y : Poly k (3+9+3) := X (sourceEntry 0)
    have rp : (ρ*p).totalDegree≤2 := (totalDegree_mul ..).trans (by simp [ρ,p])
    have op : ((1-ρ)*p).totalDegree≤2 := (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_sub ..).trans (by simp [ρ])) (totalDegree_X _).le)
    have l : (y-ρ*p).totalDegree≤2 := (totalDegree_sub ..).trans (max_le (by simp [y]) rp)
    have r : (y+(1-ρ)*p).totalDegree≤2 := (totalDegree_add ..).trans (max_le (by simp [y]) op)
    exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (by simp)) l)) r)
  have degQ : Q.totalDegree≤2 := by
    rw [show Q=geometric scalarDenominator from rfl,deg]
    exact (totalDegree_mul ..).trans (by simp)
  have degN : N.totalDegree≤6 := by
    rw [show N=geometric (scalarNumerator A B c) from rfl,deg]
    let h (i : Fin 6) : Poly k (3+(6+3)+3) := X (scalarEntry 0)*rename (fun j : Fin 2 ↦ sourceEntry j.succ) (B i)+X (tangentEntry i)
    have dh (i : Fin 6) : (h i).totalDegree≤3 := (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_rename_le ..).trans (hb i).totalDegree_le)))
      (by simp))
    apply (totalDegree_sub ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans (Nat.add_le_add (show _≤4 from ?_) (show _≤2 from ?_))
      · apply (totalDegree_add ..).trans (max_le _ _)
        · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_rename_le ..).trans hc.totalDegree_le))
        · exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)
      · exact (totalDegree_mul ..).trans (by simp)
    · have inner (i j : Fin 6) : (C (A i j)*h j).totalDegree≤3 :=
        (totalDegree_mul (C (A i j)) (h j)).trans (by simpa only [totalDegree_C,zero_add] using dh j)
      have row (i : Fin 6) : (∑ j,C (A i j)*h j).totalDegree≤3 := totalDegree_finsetSum_le fun j _ ↦ inner i j
      exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul (h i) _).trans (Nat.add_le_add (dh i) (row i))
  have dom : joint Z.domain=W := by
    ext x
    change eval₂Hom _ (Fin.append (front x) (back x)) _≠0 ↔ eval x D≠0
    rw [show Fin.append (front (n:=3) x) (back (m:=3+9) x)=x from Fin.append_castAdd_natAdd]
    simp only [D,geometric,eval_map]
    rfl
  have den (x : Vec K (3+9+3)) (hx : eval x D≠0) : eval x Q≠0 := by
    simp only [D,Q,geometric,scalarMaskPoly,scalarDenominator,map_mul,mul_ne_zero_iff] at hx ⊢
    exact hx.1.1
  have val (x : Vec K (3+9+3)) : Z.value (front x) (back x)=eval x N/eval x Q := by
    change eval₂Hom _ (Fin.append (front x) (back x)) _/eval₂Hom _ (Fin.append (front x) (back x)) _=_
    rw [show Fin.append (front (n:=3) x) (back (m:=3+9) x)=x from Fin.append_castAdd_natAdd]
    exact congrArg₂ (· / ·) (MvPolynomial.eval_map _ x (scalarNumerator A B c)).symm
      (MvPolynomial.eval_map _ x (scalarDenominator (k:=k))).symm
  have rep (x : Vec K (3+9+3)) (hx : eval x D≠0) : Z.value (front x) (back x)*eval x Q=eval x N := by
    rw [val,div_mul_cancel₀ _ (den x hx)]
  let U : Chart K (3+9+3) := ⟨[],[D]⟩
  have cx : complexity W 16 := by
    rw [show W=U.carrier by ext x;simp [W,U,Chart.carrier]]
    exact ⟨by decide,[U],by change 1≤16;decide,by simp [U,Chart.bounded];omega,by simp⟩
  change complexity (joint Z.domain) _ ∧ complexity (functionGraph (joint Z.domain) _) _ ∧
    complexity (functionGraph (joint Z.domain) _) _ ∧ regOn (joint Z.domain) _ ∧ regOn (joint Z.domain) _ ∧ _
  rw [dom]
  refine ⟨cx,RatioLeray.principalFractionGraph_complexity (by decide) (by decide) D Q N _
      (by omega) (by omega) (by omega) den rep,
    RatioLeray.principalFractionGraph_complexity (by decide) (by decide) D 1 1 _ (by omega)
      (by simp) (by simp) (by simp) (by intro x _;simp [scalarFamily]),?_,?_,?_⟩
  · exact fun x hx ↦ ⟨N,Q,den x hx,fun y hy _ ↦ rep y hy⟩
  · exact fun x _ ↦ ⟨1,1,by simp,fun y _ _ ↦ by simp [scalarFamily]⟩
  · simp [scalarFamily]

/-- Specializing the common scalar family at a ground-field scalar pair gives
every original compact cohomology rank at all nine geometric frequencies. -/
theorem scalarFamily_fixedRank [Fintype k] (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ ρ p : k) (ns : σ≠0) (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (odd : ringChar k≠2) (ψ : AddChar k ℂ) (w : Vec (Alg k) (6+3)) (i : ℕ) :
    let η := algebraMap k (Alg k)
    referenceEtale.rank (scalarFamily A B c) ψ (Fin.append ![η σ,η ρ,η p] w) i =
      referenceEtale.rank (phase A B c σ ρ p) ψ w i := by
  intro η
  let Z := scalarFamily A B c
  let z := Fin.append ![η σ,η ρ,η p] w
  have comp (t : Vec (Alg k) 3) := scalarValues A B c (η σ) (η ρ) (η p) w t ((map_ne_zero η).mpr ns)
  apply Fourier.boundedSignedRanks_congrOn Z (scalarFamily_bounded A B c hb hc) z
    (phase A B c σ ρ p) (bounded A B c σ ρ p ns hb hc) w _ _ _ referenceEtaleGraphSeed geometricCoefficientEmbedding odd ψ i
  · exact Set.ext fun t ↦ (comp t).1
  · exact fun t ht ↦ (comp t).2 ((comp t).1.mp ht)
  · exact fun _ _ ↦ rfl

/-- A nonzero sixth rank of the common family at any geometric parameter
forces constancy on its whole retained ternary fibre. -/
theorem scalarFamily_sixthRank_constant : ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (ψ : AddChar k ℂ) (z : Vec (Alg k) (3+(6+3))), ψ≠1 →
    let Z := scalarFamily A B c
    referenceEtale.rank Z ψ z 6≠0 → ∃ a : Alg k,∀ t∈Z.domain z,Z.value z t=a := by
  obtain ⟨p₀,van⟩ := ternaryTopVanishing (3+(6+3)) 16
  refine ⟨p₀,?_⟩
  intro k _ _ large A B c hb hc ψ z nt Z live
  by_contra nc
  exact live (van k large Z ψ z (scalarFamily_bounded A B c hb hc)
    (scalarFamily_definedOver A B c) (fun _ _ _ ↦ rfl) nt nc)

end DimensionGrowth.NineRegular
