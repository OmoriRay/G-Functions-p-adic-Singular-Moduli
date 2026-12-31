import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inflateSync } from 'node:zlib';
import { execFileSync, spawnSync } from 'node:child_process';

process.chdir(fileURLToPath(new URL('../', import.meta.url)));
const read = path => readFileSync(path, 'latin1');
const title = 'Pointwise p-adic Approximation of Singular Moduli via G-Functions, Full Orbit Averages, and Sharp Thresholds for Transcendental Local Centers';
const version = '5.0.0';
const date = 'December 31, 2026';
const author = 'omoriray';

function checkTree(dir) {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (dir === '.' && entry.name === '.git') continue;
    const path = join(dir, entry.name);
    assert.match(entry.name, /^[\x20-\x7e]+$/, path);
    if (entry.isDirectory()) checkTree(path);
    else {
      assert(entry.isFile(), 'Unexpected filesystem entry ' + path);
      assert.doesNotMatch(read(path), /[^\t\n\r\x20-\x7e]/,
        path + ' contains non-ASCII or control bytes. After Tectonic run node scripts/ascii-pdf.mjs');
    }
  }
}

// Compare the page drawing commands, ignoring timestamps and compression.
function pages(pdf, byline) {
  assert.doesNotMatch(pdf, /[^\t\n\r\x20-\x7e]/);
  assert(pdf.startsWith('%PDF-1.5\n%ASCII\n') && pdf.endsWith('%%EOF\n'));
  const streams = [...pdf.matchAll(/\nstream\n([\da-f\n]+)>\nendstream/g)]
    .map(m => inflateSync(Buffer.from(m[1].replaceAll('\n', ''), 'hex')).toString('latin1'));
  const hex = value => Buffer.from('\ufeff' + value, 'utf16le').swap16().toString('hex');
  assert(streams.some(s => s.includes('/Title<' + hex(title) + '>/Author<' + hex(byline) + '>')),
    'PDF title or author mismatch');
  const content = streams.filter(s => s.includes(' BT '));
  assert(content.length, 'Missing PDF pages');
  return content;
}

function checkPaper(path) {
  const src = read(path);
  assert.doesNotMatch(src, /check\s*\.\s*mjs|\.github|scripts[\\/]|verify_\w+\.py/i, 'Infrastructure in ' + path);
  const tex = src.replaceAll('\r\n', '\n').replace(/(?<!\\)%.*/g, '');
  assert.doesNotMatch(tex, /\\tag\b|\\numberwithin\{equation\}|\\setcounter\{equation\}/);
  const matches = pattern => Array.from(tex.matchAll(pattern), m => m[1]);
  const labels = matches(/\\label\{([^}]+)\}/g);
  const refs = matches(/\\(?:ref|eqref|pageref|autoref|nameref)\*?\{([^}]+)\}/g);
  const keys = matches(/\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}/g);
  const cites = matches(/\\cite(?:\[[^\]]*\])?\{([^}]+)\}/g)
    .flatMap(group => group.split(',').map(key => key.trim()));
  assert(labels.length && keys.length, path);
  assert.equal(new Set(labels).size, labels.length, 'Duplicate label in ' + path);
  assert.equal(new Set(keys).size, keys.length, 'Duplicate bibliography key in ' + path);
  assert.deepEqual(refs.filter(k => !labels.includes(k)), [], 'Undefined references in ' + path);
  assert.deepEqual(cites.filter(k => !keys.includes(k)), [], 'Missing citations in ' + path);
  assert.deepEqual(keys.filter(k => !cites.includes(k)), [], 'Uncited entries in ' + path);
  assert.equal(matches(/\\begin\{(theorem)\}/g).length, 5);
  assert.deepEqual(matches(/\\begin\{theorem\}\\label\{([A-Z])\}/g), ['A', 'B', 'C', 'D', 'E']);
  for (const label of ['cut', 'margin', 'many', 'moments', 'sphere', 'binary', 'attain', 'isometry', 'step',
    'eightpath', 'eightpf', 'eightphi', 'eightprimitive', 'eightline', 'eightsmall', 'eightradii', 'eightrec', 'eightden']) {
    assert(labels.includes(label), 'Missing result ' + label + ' in ' + path);
  }
  assert.match(tex, /\\label\{cut\}\s*k\\log p>7858\s*\./);
  assert.match(tex, /k\\log p>1431030/);
  assert.match(tex, /k\\log p>7062\\quad\(\\zeta=1\)/);
  assert.match(tex, /k\\log p>9512\\quad\(\\zeta=\\omega\)/);
  assert.match(tex, /\\label\{eightcut\}\s*k\\log p>9330\s*\./);
  assert.match(tex, /have natural density \$7\/8\$/);
  assert.match(tex, /9329\.69554<T\(17\/100\)<9329\.69555/);
  assert.match(tex, /D_0=Q\(X\)Q\(-X\)=1\+6X\^2\+X\^4/);
  assert.match(tex, /4\\bar b B\(s\)A\(\\bar s\)\+4bA\(s\)B\(\\bar s\)/);
  const chapters = tex.split(/^\\section\{/m);
  assert.equal(chapters.length, 6);
  assert.doesNotMatch(chapters.slice(2, 4).join(''), /\\cite(?:\[[^\]]*\])?\{[^}]*\bcomp\b|\[7\]/);
  assert.match(tex, /p\^\{-\(q\+2\)\/3\+\\eps\}\+X\^\{-1\+\\eps\}/);
  assert.match(tex, /\\usepackage\[[^\]]*\bhypertexnames=false\b[^\]]*\]\{hyperref\}/);
  assert.deepEqual(matches(/pdftitle=\{([^}]*)\}/g), [title]);
  const titles = matches(/\\title(?:\[[^\]]*\])?\{([^}]*)\}/g);
  assert.deepEqual(titles.map(t => t.replace('$p$', 'p').replace('$G$', 'G').replaceAll('\n', ' ')), [title]);
  assert.deepEqual(matches(/\\date\{([^}]*)\}/g), [date + ' (v' + version + ')']);
  assert.deepEqual(matches(/pdfauthor=\{([^}]*)\}/g), [author]);
  assert.deepEqual(matches(/\\author\{([^}]*)\}/g), [author]);
  const pdf = path.replace(/\.tex$/, '.pdf');
  const log = read(path.replace(/\.tex$/, '.log'));
  assert.doesNotMatch(log, /(^!|warning:|error:|overfull|underfull|undefined (references|citations)|missing character)/im, path);
  const rebuilt = pages(read(pdf), author);
  const count = /Output written on [^\n]*\((\d+) pages/.exec(log);
  assert(count && Number(count[1]) === rebuilt.length, 'TeX and PDF page counts differ');
  const lemmas = matches(/\\begin\{lemma\}\[([^\]]+)\]/g);
  for (const name of ['Quotient-space action', 'Exterior-product argument', 'Local conjugation']) {
    assert(lemmas.includes(name), 'Missing lemma ' + name);
  }
  if (process.argv.includes('--compare-head')) {
    const original = execFileSync('git', ['show', 'HEAD:' + pdf], { encoding: 'latin1' });
    assert.deepEqual(rebuilt, pages(original, author), 'Stale pages in ' + pdf);
  }

  const heading = '\\subsection{Methodology and AI Assistance Disclosure}';
  assert.equal(src.split(heading).length, 2);
  assert.deepEqual(src.match(/^% (?:BEGIN|END)_DISCLOSURE$/gm),
    ['% BEGIN_DISCLOSURE', '% END_DISCLOSURE']);
  const block = /% BEGIN_DISCLOSURE\r?\n([\s\S]+?)\r?\n% END_DISCLOSURE/.exec(src);
  assert(block && block[1].includes('OpenAI') && block[1].includes('Codex'));
  assert.doesNotMatch(block[1], /\\(?:begin|end|section|subsection|bibitem|label)\b/);
  const sections = [...src.matchAll(/^\\subsection\*?\{.*\}$/gm)];
  assert.equal(sections[0][0], heading);
  assert.equal(sections[1][0], '\\subsection{Depth and averaging conventions}');
  assert.equal(src.slice(sections[0].index, sections[1].index).replaceAll('\r\n', '\n'),
    heading + '\n' + block[0].replaceAll('\r\n', '\n') + '\n\n');
  assert(block[1].includes(author + ' directed the project and is solely responsible'));
  console.log(path + ' has ' + labels.length + ' labels and ' + keys.length + ' cited entries, ' + rebuilt.length + ' pages');
  return { rendered: rebuilt, source: src };
}

checkTree('.');
const main = checkPaper('paper/main.tex');
const journal = checkPaper('paper/tlms-submission.tex');
assert.deepEqual(journal.rendered, main.rendered, 'Different PDF page commands');
assert.equal(journal.source, main.source, 'Manuscript sources must be byte-identical');
const metadata = JSON.parse(read('.zenodo.json'));
assert.equal(metadata.title, title);
assert.equal(metadata.version, version);
assert.equal(metadata.publication_date, undefined, 'Draft must omit publication date');
assert.match(metadata.description, /^Draft pending independent review\..*9330.*density 7\/8/);
assert.deepEqual(metadata.creators, [{ name: author }]);
assert(metadata.keywords.includes('ternary quadratic forms'));
const readme = read('README.md').split(/\r?\n/);
assert.equal(readme[0], '# ' + title);
assert(readme[2].includes('https://doi.org/10.5281/zenodo.25656611'));
assert.equal(readme[4], 'Version ' + version + ', ' + date + '.');
assert.equal(readme[6], '**Sole responsible author** ' + author);
assert.match(readme.join('\n'), /pending independent review.*\n[\s\S]*9330[\s\S]*density \$7\/8\$/);
const cff = read('CITATION.cff').replaceAll('\r\n', '\n');
assert.deepEqual(cff.match(/^ *title:.*$/gm), ['title: "' + title + '"', '  title: "' + title + '"']);
assert.deepEqual(cff.match(/^ *version:.*$/gm), ['version: "' + version + '"']);
assert.doesNotMatch(cff, /^ *date-released:/m);
assert.deepEqual(cff.match(/^ *notes:.*$/gm), ['  notes: "Draft v' + version + ', ' + date + '. Pending independent review."']);
assert.match(cff, /^abstract: ".*9330.*density 7\/8/m);
assert.deepEqual(cff.match(/^ *authors:\n(?: +- .*\n)+/gm),
  ['authors:\n  - family-names: "' + author + '"\n', '  authors:\n    - family-names: "' + author + '"\n']);
console.log('ASCII, metadata and edition sync passed');

assert.match(metadata.description, /OpenAI Codex.*Section 1\.1/);
for (const file of ['verify_gfunction_bounds.py', 'verify_averages_and_thresholds.py', 'verify_refinements.py',
  'verify_v4_eisenstein_and_symmetric.py', 'verify_v5_minus8.py']) {
  const result = spawnSync('python', ['-B', 'scripts/' + file], { stdio: 'inherit' });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, file + ' failed');
  console.log(file + ' exit ' + result.status);
}
console.log('All checks passed.');
