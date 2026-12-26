#let ink = rgb("#183247")
#let accent = rgb("#275b68")
#let paper(short, title, abstract, body) = {
  set document(title: title)
  set page(paper: "a4", margin: (top: 26mm, bottom: 25mm, x: 27mm),
    header: context if counter(page).get().first() > 1 {
      set text(size: 8.6pt, fill: accent)
      [#smallcaps(short) #h(1fr) 26 December 2026]
      v(-4pt)
      line(length: 100%,stroke: .45pt+rgb("#bdcbd1"))
    },
    footer: align(center, text(size: 9pt, fill: ink, context counter(page).display("1"))))
  set text(font: ("Libertinus Serif","Cambria","Cambria Math"), size: 11pt,lang:"en",fill:rgb("#151e25"))
  set par(justify:true,leading:.60em,spacing:.74em)
  set math.equation(numbering: "(1)")
  set heading(numbering:"1.1")
  show heading.where(level:1):set text(size:15pt,fill:ink)
  show heading.where(level:2):set text(size:12pt,fill:accent)
  show link:set text(fill:accent)
  align(center)[#text(9pt,fill:accent,tracking:1pt)[RESEARCH MANUSCRIPT  /  26 DECEMBER 2026]]
  v(7pt)
  align(center,[#set par(justify:false);#text(19pt,hyphenate:false,weight:"bold",fill:ink,title)])
  v(6pt)
  pad(x:10pt)[#set text(size:10.2pt)
    *Abstract.* #abstract]
  v(2pt)
  body
}
#let th(label, body) = block(breakable:true,inset:(left:10pt),stroke:(left:1.25pt+accent),above:10pt,below:10pt)[#text(weight:"bold",fill:ink)[#label.] #body]
#let proof = text(style:"italic")[Proof.]
#let qed = box[$square.stroked$]
#let refs(body) = [#heading(numbering:none)[References] #set text(size:10pt)
#set par(hanging-indent:1.4em,spacing:.7em)
#body]



