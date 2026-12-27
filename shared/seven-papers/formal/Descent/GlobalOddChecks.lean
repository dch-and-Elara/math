import Descent.GlobalOddField

namespace Seven.Descent.Global

open OddArchive Seven.Mumford
noncomputable section

def oddU (a : Side) (u : QPoly) : O a :=
  IPoly.eval (z a) (IPoly.scale (clearDen u).1 (clearDen u).2)

def extra (a : Side) (p : ℕ) (f : OddFactor) (u : QPoly) : Bool :=
  decide ((oddU a u : K a) = QPoly.eval (root a) u * ((clearDen u).1 : K a)^2) &&
    nonzeroTest p (piOf a f) (oddU a u)

def checkedValue (a : Side) (p : ℕ) (f : OddFactor) (q : QPoly) (v : OddValue) : Bool :=
  extra a p f (v.division.getD (0,q)).2

def checks (a : Side) (p : ℕ) (fs : List OddFactor) (qs : List QPoly)
    (vs : List (List OddValue)) : Bool :=
  (qs.zip vs).all fun (q,ws) =>
    (fs.zip ws).all fun (f,v) => checkedValue a p f q v

def factorsOK (a : Side) (p : ℕ) (fs : List OddFactor) : Bool :=
  let gs := (fs.map (piOf a)).map (fun x : O a => (x : K a))
  (fs.all (oddFactorTest a p)) && decide (p ∈ support ∧ 2 < p ∧ gs.Nodup) &&
    (above a p).all (fun x => decide ((x : K a) ∈ gs))

def extraRow (c : OddArchive.CheckedRow) : Bool :=
  let r := c.run
  let row := r.localRows[c.index]
  let fs := c.place.factors
  let p := c.place.prime
  decide (r.side = c.place.side) &&
  checks r.side p fs (row.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta))
    c.certificate.witnesses &&
  checks r.side p fs r.generators c.certificate.generators

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def placesOdd : List OddPlace := [Jp3,Jp11,Jp19,Jp71,Jp79,Jp797,Jp1181,Jp3617,Jp85121,Bp3,Bp11,Bp19,Bp71,Bp79,Bp797,Bp1181,Bp3617,Bp85121]
theorem factors_verified : placesOdd.all (fun v => factorsOK v.side v.prime v.factors) = true := by
  decide +kernel

theorem odd_coverage_places : rows.all (fun c =>
    decide (c.place.prime ∈ support ∧ 2 < c.place.prime)) = true := by decide +kernel

end
end Seven.Descent.Global
